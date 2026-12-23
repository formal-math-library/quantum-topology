/-
The bands of several circles put in one by one, in any order.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandClosureSquare
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandCommute
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.StepFamily

/-!
# Stages of bands

On a fixed set of vertices a surface closed by discs is given for every finite set of circles,
each with one more band than the ones before, the band of a circle having the same sides in all
of them.  Then the bands of all circles have one composite, in whatever order they are put in.

## Main definitions

* `TuraevViro.Excision.StageBand`: a band between two of them.
* `TuraevViro.Excision.BandStages`: the surfaces.
* `TuraevViro.Excision.BandStages.step`: the map of one band between two of them.
* `TuraevViro.Excision.BandStages.family`: **the maps of the bands of a set of circles.**

## Main results

* `TuraevViro.Excision.BandStages.hasCommutingSteps`: the bands commute.
* `TuraevViro.Excision.BandStages.step_eq`: any band with the sides of a circle gives its step.
-/

universe w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex StringNet
open ShortProofs.TuraevViroExtended
open ShortProofs.TuraevViroExtended.Pieces

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

/-- Pairings read twice at equal colours. -/
theorem castPairing_castPairing {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {x₁ x₂ y₁ y₂ z₁ z₂ : Center C} (g₁ : x₁ = y₁) (g₂ : x₂ = y₂) (h₁ : y₁ = z₁) (h₂ : y₂ = z₂)
    (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C)) :
    castPairing g₁ g₂ (castPairing h₁ h₂ π) = castPairing (g₁.trans h₁) (g₂.trans h₂) π := by
  subst g₁ g₂ h₁ h₂
  simp [castPairing]

/-- A band of the plan `Pl` from `U` to `T` on the same vertices, the discs of both being discs
of one family by `dU` and `dT`, with the sides `side` and the cut `cut`. -/
structure StageBand {n : ℕ} {ι₀ ι₁ ι α I : Type} {word : I → List α} {L : List α}
    {K₁ : PreAbstractSimplicialComplex (Fin n)} {P₁ : Set (Fin 3 → Fin n)} {v₁ : ι₁ → Fin n}
    {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
    (Pl : MergePlan word L) (U : DiscClosure K₁ P₁ v₁) (T : DiscClosure K P v) (dU : ι₁ → ι₀)
    (dT : ι → ι₀) (left right : ι₀) (side : α → Fin n × Fin n) (cut : Fin n × Fin n) where
  /-- The first disc joined. -/
  fst : ι₁
  /-- The second disc joined. -/
  snd : ι₁
  /-- The discs that stay. -/
  keepDisc : ι → ι₁
  /-- The darts of the band. -/
  emb : α → K.Dart
  /-- The triangles of the band. -/
  tri : I → K.OrdTriangle
  /-- The cut of the band. -/
  cutDart : K.Dart
  isBandClosure : IsBandClosure Pl U T fst snd id keepDisc emb tri cutDart
  disc_fst : dU fst = left
  disc_snd : dU snd = right
  disc_comp : dU ∘ keepDisc = dT
  side_eq : ∀ x, (emb x).1 = side x
  cut_eq : cutDart.1 = cut

namespace StageBand

variable {n : ℕ} {ι₀ ι₁ ι₂ ι₃ ι α β I I' : Type} {word : I → List α} {L : List α}
  {word' : I' → List β} {L' : List β}
  {K₁ K₂ K₃ K : PreAbstractSimplicialComplex (Fin n)} {P₁ P₂ P₃ P : Set (Fin 3 → Fin n)}
  {v₁ : ι₁ → Fin n} {v₂ : ι₂ → Fin n} {v₃ : ι₃ → Fin n} {v : ι → Fin n}
  {Pl : MergePlan word L} {Pl' : MergePlan word' L'} {U : DiscClosure K₁ P₁ v₁}
  {T₁ : DiscClosure K₂ P₂ v₂} {T₂ : DiscClosure K₃ P₃ v₃} {T : DiscClosure K P v}
  {dU : ι₁ → ι₀} {d₁ : ι₂ → ι₀} {d₂ : ι₃ → ι₀} {dT : ι → ι₀} {left right left' right' : ι₀}
  {side : α → Fin n × Fin n} {side' : β → Fin n × Fin n} {cut cut' : Fin n × Fin n}
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hs : Pl.spokes ≠ []) (hs' : Pl'.spokes ≠ []) (Y : ι₀ → Center C)

/-- The map of the band at colours of the common family of discs. -/
def map (S : StageBand Pl U T dU dT left right side cut)
    (π : Y right ⊗ Y left ⟶ 𝟙_ (Center C)) :
    U.space k (Y ∘ dU) →ₗ[k] T.space k (Y ∘ dT) :=
  spaceCast k T (congrArg (Y ∘ ·) S.disc_comp) ∘ₗ
    S.isBandClosure.isBandGluing.bandMap k hs (Y ∘ dU) r
      (castPairing (congrArg Y S.disc_fst) (congrArg Y S.disc_snd) π)

/-- **A band with given sides has one map.** -/
theorem map_eq (hU : Function.Injective dU) (hw : ∀ i, word i ≠ [])
    (S S' : StageBand Pl U T dU dT left right side cut)
    (π : Y right ⊗ Y left ⟶ 𝟙_ (Center C)) : S.map k r hs Y π = S'.map k r hs Y π := by
  obtain ⟨a, b, jD, emb, tri, c, h, ha, hb, hd, hside, hc⟩ := S
  obtain ⟨a', b', jD', emb', tri', c', h', ha', hb', hd', hside', hc'⟩ := S'
  obtain rfl : a = a' := hU (ha.trans ha'.symm)
  obtain rfl : b = b' := hU (hb.trans hb'.symm)
  obtain rfl : jD = jD' := funext fun e => hU ((congrFun hd e).trans (congrFun hd' e).symm)
  obtain rfl : emb = emb' := funext fun x => Subtype.ext ((hside x).trans (hside' x).symm)
  obtain rfl : c = c' := Subtype.ext (hc.trans hc'.symm)
  obtain rfl : tri = tri' := funext fun i => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hw i)
    have hm := List.mem_map_of_mem (f := emb) hx
    have h₁ := (mem_walk_base_iff T.toMap T.base.2 _ _).1 (h.band.walk_eq i ▸ hm)
    have h₂ := (mem_walk_base_iff T.toMap T.base.2 _ _).1 (h'.band.walk_eq i ▸ hm)
    exact Sum.inl_injective (h₁.symm.trans h₂)
  rfl

/-- **Two bands in either order have one map.** -/
theorem map_comp_map (hU : Function.Injective dU)
    (hall : ∀ i, i ∈ Pl.faces) (hcov : ∀ x, ∃ i, x ∈ word i)
    (hall' : ∀ i, i ∈ Pl'.faces) (hcov' : ∀ x, ∃ i, x ∈ word' i)
    (A : StageBand Pl U T₁ dU d₁ left right side cut)
    (B : StageBand Pl' U T₂ dU d₂ left' right' side' cut')
    (A' : StageBand Pl T₂ T d₂ dT left right side cut)
    (B' : StageBand Pl' T₁ T d₁ dT left' right' side' cut')
    (π : Y right ⊗ Y left ⟶ 𝟙_ (Center C)) (π' : Y right' ⊗ Y left' ⟶ 𝟙_ (Center C)) :
    B'.map k r hs' Y π' ∘ₗ A.map k r hs Y π = A'.map k r hs Y π ∘ₗ B.map k r hs' Y π' := by
  obtain ⟨a, b, jA, eA, tA, cA, A, ha, hb, hA, sA, -⟩ := A
  obtain ⟨c, d, jB, eB, tB, cB, B, hc, hd, hB, sB, -⟩ := B
  obtain ⟨a', b', jA', eA', tA', cA', A', ha', hb', hA', sA', -⟩ := A'
  obtain ⟨c', d', jB', eB', tB', cB', B', hc', hd', hB', sB', -⟩ := B'
  have hp : IsBandPair a b c d c' d' a' b' jA jB jA' jB' eA eB eA' eB' A.dartMap B.dartMap
      A'.dartMap B'.dartMap :=
    ⟨hU ((congrFun hB a').trans (ha'.trans ha.symm)),
      hU ((congrFun hB b').trans (hb'.trans hb.symm)),
      hU ((congrFun hA c').trans (hc'.trans hc.symm)),
      hU ((congrFun hA d').trans (hd'.trans hd.symm)),
      funext fun e => hU ((congrFun hA (jB' e)).trans ((congrFun hB' e).trans
        ((congrFun hA' e).symm.trans (congrFun hB (jA' e)).symm))),
      fun x => Subtype.ext ((sA x).trans (sA' x).symm),
      fun x => Subtype.ext ((sB x).trans (sB' x).symm), fun z => Subtype.ext rfl⟩
  have hpair := hp.bandMap_comp_bandMap A.isBandGluing B.isBandGluing A'.isBandGluing
    B'.isBandGluing k hall hcov hall' hcov' hs hs' (Y ∘ dU) r
    (castPairing (congrArg Y ha) (congrArg Y hb) π)
    (castPairing (congrArg Y hc) (congrArg Y hd) π')
  refine LinearMap.ext fun x => ?_
  simp only [map, LinearMap.comp_apply]
  have hYA : (Y ∘ dU) ∘ jA = Y ∘ d₁ := congrArg (Y ∘ ·) hA
  have hYB : (Y ∘ dU) ∘ jB = Y ∘ d₂ := congrArg (Y ∘ ·) hB
  rw [B'.isBandGluing.bandMap_spaceCast k r hs' hYA
      ((congrFun hYA c').trans (congrArg Y hc')) ((congrFun hYA d').trans (congrArg Y hd')),
    A'.isBandGluing.bandMap_spaceCast k r hs hYB
      ((congrFun hYB a').trans (congrArg Y ha')) ((congrFun hYB b').trans (congrArg Y hb')),
    spaceCast_spaceCast, spaceCast_spaceCast]
  have hx := LinearMap.congr_fun hpair x
  simp only [LinearMap.comp_apply, castPairing_castPairing] at hx
  have hYT : ((Y ∘ dU) ∘ jB) ∘ jA' = Y ∘ dT :=
    funext fun e => congrArg Y ((congrFun hB (jA' e)).trans (congrFun hA' e))
  refine Eq.trans ?_ (congrArg (spaceCast k T hYT) hx)
  rw [spaceCast_spaceCast]

end StageBand

/-- Surfaces closed by discs for the sets of circles in `J`, on the same vertices: that of
`insert j S` is that of `S` with a band of the plan `Pl j` between the discs `left j` and
`right j`, with the sides `side j` and the cut `cut j`. -/
structure BandStages (n : ℕ) (ι₀ : Type) {J : Type} [DecidableEq J] {α I : J → Type}
    {word : ∀ j, I j → List (α j)} {L : ∀ j, List (α j)}
    (Pl : ∀ j, MergePlan (word j) (L j)) where
  /-- The discs of a stage. -/
  Disc : Finset J → Type
  /-- The complex of a stage. -/
  complex : Finset J → PreAbstractSimplicialComplex (Fin n)
  /-- The orientations of its triangles. -/
  orient : Finset J → Set (Fin 3 → Fin n)
  /-- Its marked vertices. -/
  marked : ∀ S, Disc S → Fin n
  /-- A stage, closed by discs. -/
  closure : ∀ S, DiscClosure (complex S) (orient S) (marked S)
  /-- The discs of a stage as discs of the beginning. -/
  disc : ∀ S, Disc S → ι₀
  injective_disc : ∀ S, Function.Injective (disc S)
  /-- The first disc of the band of a circle. -/
  left : J → ι₀
  /-- The second disc of the band of a circle. -/
  right : J → ι₀
  /-- The vertices of the sides of a band. -/
  side : ∀ j, α j → Fin n × Fin n
  /-- The vertices of the cut of a band. -/
  cut : J → Fin n × Fin n
  mem_faces : ∀ j i, i ∈ (Pl j).faces
  exists_mem_word : ∀ j x, ∃ i, x ∈ word j i
  word_ne : ∀ j i, word j i ≠ []
  spokes_ne : ∀ j, (Pl j).spokes ≠ []
  nonempty_band : ∀ {S T : Finset J} (j : J), j ∉ S → T = insert j S →
    Nonempty (StageBand (Pl j) (closure S) (closure T) (disc S) (disc T) (left j) (right j)
      (side j) (cut j))

namespace BandStages

variable {n : ℕ} {ι₀ J : Type} [DecidableEq J] {α I : J → Type}
  {word : ∀ j, I j → List (α j)} {L : ∀ j, List (α j)} {Pl : ∀ j, MergePlan (word j) (L j)}
  (B : BandStages n ι₀ Pl) (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (Y : ι₀ → Center C) (π : ∀ j, Y (B.right j) ⊗ Y (B.left j) ⟶ 𝟙_ (Center C))

/-- The states of a stage at the colours of the beginning. -/
abbrev States (S : Finset J) : Type _ :=
  (B.closure S).space k (Y ∘ B.disc S)

/-- The map of the band of a circle between two stages. -/
def step {S T : Finset J} (j : J) (hj : j ∉ S) (hT : T = insert j S) :
    B.States k Y S →ₗ[k] B.States k Y T :=
  (B.nonempty_band j hj hT).some.map k r (B.spokes_ne j) Y (π j)

/-- **Any band with the sides of a circle gives its step.** -/
theorem step_eq {S T : Finset J} (j : J) (hj : j ∉ S) (hT : T = insert j S)
    (A : StageBand (Pl j) (B.closure S) (B.closure T) (B.disc S) (B.disc T) (B.left j)
      (B.right j) (B.side j) (B.cut j)) :
    B.step k r Y π j hj hT = A.map k r (B.spokes_ne j) Y (π j) :=
  StageBand.map_eq k r _ Y (B.injective_disc S) (B.word_ne j) _ A (π j)

/-- **The bands commute.** -/
theorem hasCommutingSteps : HasCommutingSteps (M := B.States k Y) (B.step k r Y π) :=
  fun {S} {_} {_} {_} i j _ _ _ _ _ _ _ _ _ => StageBand.map_comp_map k r (B.spokes_ne i)
    (B.spokes_ne j) Y (B.injective_disc S) (B.mem_faces i) (B.exists_mem_word i) (B.mem_faces j)
    (B.exists_mem_word j) _ _ _ _ (π i) (π j)

/-- **The maps of the bands of a set of circles**, in whatever order. -/
def family : ∀ S, B.States k Y ∅ →ₗ[k] B.States k Y S :=
  (exists_isStepFamily (B.hasCommutingSteps k r Y π)).choose

/-- The maps of the bands are compatible with every step. -/
theorem isStepFamily_family : IsStepFamily (M := B.States k Y) (B.step k r Y π)
    (B.family k r Y π) :=
  (exists_isStepFamily (B.hasCommutingSteps k r Y π)).choose_spec

end BandStages

end TuraevViro.Excision
