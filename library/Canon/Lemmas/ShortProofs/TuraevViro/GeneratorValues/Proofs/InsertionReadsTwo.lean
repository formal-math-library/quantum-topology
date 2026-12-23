/-
The functionals of bands after the insertion of the bands of two circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.RangeUnion
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.RegroupPart
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.InsertionReads
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.InsertionSpine
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandPart

/-!
# Two circles read before the insertion

A surface with two circles to be banded is the union of three parts: the first circle is between
the first and the third part, the second between the second and the third.  With the first band
put in, the first and the third part make one surface beside the second one.  A band of the whole
is read on a tube between these two, and a band of that surface on a tube between the first and
the third part.  Spines of the first and the third part give a joined spine of that surface.

## Main results

* `family_singleton_spaceUnion`: the maps of one band on a union with a bystander.
* `exists_band_tube_insertion_two`: **two circles between three parts.**
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViro (IsDisjointUnion)
open ShortProofs.TuraevViroExtended.Pieces
open _root_.TuraevViro _root_.TuraevViro.Excision _root_.TuraevViro.Surfaces
open PreAbstractSimplicialComplex Function
open scoped TensorProduct

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

section Stages

variable {n n₁ nS : ℕ} {ι₀ J ι₁ ι₁' ιS : Type} [DecidableEq J] {α I : J → Type}
  {word : ∀ j, I j → List (α j)} {L : ∀ j, List (α j)} {Pl : ∀ j, MergePlan (word j) (L j)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)} {v₀ : ι₀ → Fin n}
  {K₁ K₁' : PreAbstractSimplicialComplex (Fin n₁)} {P₁ P₁' : Set (Fin 3 → Fin n₁)}
  {v₁ : ι₁ → Fin n₁} {v₁' : ι₁' → Fin n₁}
  {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)} {vS : ιS → Fin nS}
  {U : DiscClosure K₀ P₀ v₀} {U₁ : DiscClosure K₁ P₁ v₁} {T₁ : DiscClosure K₁' P₁' v₁'}
  {S : DiscClosure KS PS vS} {i₁ : Fin n₁ → Fin n} {i₂ : Fin nS → Fin n}

/-- The maps of the band of one circle on a state of a part and a state of a bystander: the band
of the part on the one, beside the other. -/
theorem family_singleton_spaceUnion (B : BandStages n ι₀ Pl)
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (j : J) (hins : ({j} : Finset J) = insert j ∅)
    (hbij : Bijective (B.disc ∅))
    (R : IsRelabelling (B.closure ∅) U (Equiv.refl _) (Equiv.ofBijective _ hbij))
    {s₁ : ι₁ → ι₀} {s₂ : ιS → ι₀} (hd : IsDisjointUnion U S U₁ i₂ i₁ s₂ s₁)
    {j₁ : ι₁ → B.Disc ∅} {j₂ : ιS → B.Disc ∅}
    (hV₀ : IsDisjointUnion (B.closure ∅) U₁ S i₁ i₂ j₁ j₂)
    (hj₁ : ∀ x, B.disc ∅ (j₁ x) = s₁ x) (hj₂ : ∀ x, B.disc ∅ (j₂ x) = s₂ x)
    {t₁ : ι₁' → B.Disc {j}} {t₂ : ιS → B.Disc {j}}
    (hV₁ : IsDisjointUnion (B.closure {j}) T₁ S i₁ i₂ t₁ t₂)
    (he₂ : B.disc {j} ∘ t₂ = B.disc ∅ ∘ j₂) {side₁ : α j → Fin n₁ × Fin n₁}
    {cut₁ : Fin n₁ × Fin n₁}
    (A₁ : StageBand (Pl j) U₁ T₁ (B.disc ∅ ∘ j₁) (B.disc {j} ∘ t₁) (B.left j) (B.right j)
      side₁ cut₁)
    (hA₁ : ∀ (Y : ι₀ → Center C) (π : Y (B.right j) ⊗ Y (B.left j) ⟶ 𝟙_ (Center C))
      (x : U₁.space k ((Y ∘ B.disc ∅) ∘ j₁)) (y : S.space k ((Y ∘ B.disc ∅) ∘ j₂)),
      (B.nonempty_band j (Finset.notMem_empty j) hins).some.map k r (B.spokes_ne j) Y π
          (hV₀.spaceUnion k (Y ∘ B.disc ∅) (x ⊗ₜ y)) =
        hV₁.spaceUnion k (Y ∘ B.disc {j})
          (A₁.map k r (B.spokes_ne j) Y π x ⊗ₜ spaceCast k S (congrArg (Y ∘ ·) he₂).symm y))
    (Y : ι₀ → Center C) (π : ∀ j, Y (B.right j) ⊗ Y (B.left j) ⟶ 𝟙_ (Center C))
    (hY₂ : Y ∘ s₂ = (Y ∘ B.disc {j}) ∘ t₂) (hY₀ : Y ∘ s₁ = (Y ∘ B.disc ∅) ∘ j₁)
    (x : S.space k (Y ∘ s₂)) (y : U₁.space k (Y ∘ s₁)) :
    B.family k r Y π {j} ((R.relabel k Y r).symm (hd.spaceUnion k Y (x ⊗ₜ y))) =
      hV₁.symm.spaceUnion k _ (spaceCast k S hY₂ x ⊗ₜ
        A₁.map k r (B.spokes_ne j) Y (π j) (spaceCast k U₁ hY₀ y)) := by
  refine (LinearMap.congr_fun ((B.isStepFamily_family k r Y π).step_comp j
    (Finset.notMem_empty j) hins) _).trans ?_
  refine (congrArg (B.step k r Y π j (Finset.notMem_empty j) hins)
    ((LinearMap.congr_fun (B.isStepFamily_family k r Y π).empty _).trans
      (relabel_symm_spaceUnion_discs r hr R hV₀.symm hd hj₂ hj₁ Y x y))).trans ?_
  rw [hV₀.spaceUnion_symm]
  refine Eq.trans ?_ (hV₁.spaceUnion_symm k _ _ _).symm
  refine (hA₁ Y (π j) _ _).trans ?_
  exact congrArg _ (congrArg₂ _ rfl (spaceCast_spaceCast k _ _ _ _))

end Stages

section Band

variable {n n₁ n₂ : ℕ} {ι₀ ι₅ ι ι₁ ι₂ α I : Type} {word : I → List α} {L : List α}
  {Pl : MergePlan word L} {K₅ K : PreAbstractSimplicialComplex (Fin n)}
  {P₅ P : Set (Fin 3 → Fin n)} {v₅ : ι₅ → Fin n} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {S₅ : DiscClosure K₅ P₅ v₅} {T : DiscClosure K P v} {U₁ : DiscClosure K₁ P₁ v₁}
  {U₂ : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι₅}
  {j₂ : ι₂ → ι₅} {dU : ι₅ → ι₀} {dT : ι → ι₀} {left right : ι₀}
  {side : α → Fin n × Fin n} {cut : Fin n × Fin n}

/-- A band between stages maps unions of vectors in the images to the image. -/
theorem map_spaceUnion_mem_range (A : StageBand Pl S₅ T dU dT left right side cut)
    (hsp : Pl.spokes ≠ []) (hU : IsDisjointUnion S₅ U₁ U₂ i₁ i₂ j₁ j₂) (Y : ι₀ → Center C)
    {Z : ι₅ → Center C} (hZ : Z = Y ∘ dU) (π : Y right ⊗ Y left ⟶ 𝟙_ (Center C))
    {x₁ : U₁.space k (Z ∘ j₁)} (h₁ : x₁ ∈ LinearMap.range (U₁.projector k (Z ∘ j₁) r))
    {x₂ : U₂.space k (Z ∘ j₂)} (h₂ : x₂ ∈ LinearMap.range (U₂.projector k (Z ∘ j₂) r)) :
    A.map k r hsp Y π (spaceCast k S₅ hZ (hU.spaceUnion k Z (x₁ ⊗ₜ x₂))) ∈
      LinearMap.range (T.projector k (Y ∘ dT) r) := by
  subst hZ
  obtain ⟨a, b, jD, emb, tri, c, h, hfa, hfb, hjd, hside, hc⟩ := A
  subst hjd
  obtain ⟨w, hw⟩ := (hU.rangeUnion k _ r (⟨x₁, h₁⟩ ⊗ₜ ⟨x₂, h₂⟩)).2
  rw [hU.coe_rangeUnion_tmul k] at hw
  refine ⟨h.isBandGluing.bandMap k hsp (Y ∘ dU) r
    (castPairing (congrArg Y hfa) (congrArg Y hfb) π) w, ?_⟩
  exact (LinearMap.congr_fun (h.isBandGluing.bandMap_comp_projector k r hsp (Y ∘ dU) _) w).trans
    (congrArg (h.isBandGluing.bandMap k hsp (Y ∘ dU) r _) hw)

/-- **A disc kept by a band** has the sides of its disc in the second part. -/
theorem face_kept_disc_iff (A : StageBand Pl S₅ T dU dT left right side cut)
    (hd : Function.Injective dU) (hU : IsDisjointUnion S₅ U₁ U₂ i₁ i₂ j₁ j₂) {e : ι} {e₂ : ι₂}
    (he : dT e = dU (j₂ e₂)) {X : Type} {f : Fin n → X} (hf : Function.Injective f)
    {f₂ : Fin n₂ → X} (hf₂ : ∀ y, f (i₂ y) = f₂ y) :
    (∀ x, T.toMap.face x = Sum.inr e →
        ∃ z, U₂.toMap.face z = Sum.inr e₂ ∧ Prod.map f f x.1 = Prod.map f₂ f₂ z.1) ∧
      ∀ x z, U₂.toMap.face z = Sum.inr e₂ → Prod.map f f x.1 = Prod.map f₂ f₂ z.1 →
        T.toMap.face x = Sum.inr e := by
  have hk : A.keepDisc e = j₂ e₂ := hd ((congrFun A.disc_comp e).trans he)
  have hlab : ∀ z : K₂.Dart,
      Prod.map f f (A.isBandClosure.oldDart (hU.right.mapDart z)).1 = Prod.map f₂ f₂ z.1 :=
    fun z => Prod.ext (hf₂ _) (hf₂ _)
  refine ⟨fun x hx => ?_, fun x z hz hx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (A.isBandClosure.face_disc_iff x).1 hx
    rw [hk] at hy
    obtain ⟨z, hz, rfl⟩ := (face_part_disc_iff hU.right y).1 hy
    exact ⟨z, hz, hlab z⟩
  · refine (A.isBandClosure.face_disc_iff x).2 ⟨hU.right.mapDart z, ?_,
      Subtype.ext ((hf.prodMap hf) ((hlab z).trans hx.symm))⟩
    rw [hk]
    exact (face_part_disc_iff hU.right _).2 ⟨z, hz, rfl⟩

end Band

variable {n na nb n₃ nW N : ℕ} {J ι ιa ιb ι₃ ιW : Type} [DecidableEq J] [Fintype J]
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n}
  {col : Fin N → J} {nxt : Equiv.Perm (Fin N)} (hI : IsBanded K P K₀ P₀ gA gR col nxt)
  {v : ι → Fin n} {mk : J → Fin N} (hmk : ∀ j, col (mk j) = j) (T : DiscClosure K P v)
  (U : DiscClosure (bandComplex K K₀ gA gR col ∅) (bandOrientation K P K₀ gA gR col ∅)
    (bandMarked v gA gR mk ∅))
  (sh : J → LadderShape) (o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N))
  (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
    (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j))
  {KW : PreAbstractSimplicialComplex (Fin nW)} {PW : Set (Fin 3 → Fin nW)} {vW : ιW → Fin nW}
  {Ka : PreAbstractSimplicialComplex (Fin na)} {Pa : Set (Fin 3 → Fin na)} {va : ιa → Fin na}
  {Kb : PreAbstractSimplicialComplex (Fin nb)} {Pb : Set (Fin 3 → Fin nb)} {vb : ιb → Fin nb}
  {K₃ : PreAbstractSimplicialComplex (Fin n₃)} {P₃ : Set (Fin 3 → Fin n₃)} {v₃ : ι₃ → Fin n₃}
  {W : DiscClosure KW PW vW} {Ua : DiscClosure Ka Pa va} {Ub : DiscClosure Kb Pb vb}
  {U₃ : DiscClosure K₃ P₃ v₃} {a : Fin na → Fin nW} {b : Fin nb → Fin nW}
  {iW : Fin nW → Fin n} {i₃ : Fin n₃ → Fin n} {pa : ιa → ιW} {pb : ιb → ιW}
  {jW : ιW → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
  {j₃ : ι₃ → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
  (Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C)
  (π : ∀ j : J, Y (rimDisc j false) ⊗ Y (rimDisc j true) ⟶ 𝟙_ (Center C))

/-- **Two circles between three parts**: the first and the third part with the band of the first
circle are a surface `T₁` with a linear map of the states of the two parts, beside the second
part.  A band of the glued surface is read on the tube between the second part and `T₁`, and a
band of `T₁` on the tube between the first and the third part; spines of spheres on these two
parts that meet the circles at their marks make one on `T₁`.  The second circle has in `T₁` the
sides and the mark of its disc in the third part, and the map keeps the images of the operators
of the cylinders. -/
theorem exists_band_tube_insertion_two (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hU : IsDisjointUnion U W U₃ iW i₃ jW j₃) (hW : IsDisjointUnion W Ua Ub a b pa pb)
    {jA jB : J} (hne : jA ≠ jB) (hall : ∀ j, j = jA ∨ j = jB) {aA : ιa} {bB : ιb} {cA cB : ι₃}
    (haA : jW (pa aA) = rimDisc jA true) (hbB : jW (pb bB) = rimDisc jB true)
    (hcA : j₃ cA = rimDisc jA false) (hcB : j₃ cB = rimDisc jB false)
    (hrim : ∀ u, col u = jA → gA u ∈ Set.range (iW ∘ a) ∧ gR u ∈ Set.range i₃) :
    ∃ (n₁ : ℕ) (ι₁ : Type) (K₁ : PreAbstractSimplicialComplex (Fin n₁))
      (P₁ : Set (Fin 3 → Fin n₁)) (v₁ : ι₁ → Fin n₁) (T₁ : DiscClosure K₁ P₁ v₁)
      (i : Fin n₁ → Fin n) (t₁ : ι₁ → ι ⊕ {j : J // j ∉ ((({jA} : Finset J)) : Set J)} × Bool)
      (t₂ : ιb → ι ⊕ {j : J // j ∉ ((({jA} : Finset J)) : Set J)} × Bool) (c : ι₁)
      (_ : IsDisjointUnion ((hI.stages hmk T sh o hsh).closure {jA}) T₁ Ub i (iW ∘ b) t₁ t₂)
      (hc : circleDisc _ (t₁ c) = rimDisc jB false)
      (_ : ∀ x, circleDisc _ (t₂ x) = jW (pb x))
      (_ : i (v₁ c) = i₃ (v₃ cB))
      (_ : ∀ x, T₁.toMap.face x = Sum.inr c →
        ∃ z, U₃.toMap.face z = Sum.inr cB ∧ Prod.map i i x.1 = Prod.map i₃ i₃ z.1)
      (_ : ∀ x z, U₃.toMap.face z = Sum.inr cB → Prod.map i i x.1 = Prod.map i₃ i₃ z.1 →
        T₁.toMap.face x = Sum.inr c)
      (L : TensorProduct k (Ua.space k (Y ∘ jW ∘ pa)) (U₃.space k (Y ∘ j₃)) →ₗ[k]
        T₁.space k (Y ∘ circleDisc _ ∘ t₁)),
      (∀ xa ∈ LinearMap.range (Ua.projector k (Y ∘ jW ∘ pa) r),
        ∀ x₃ ∈ LinearMap.range (U₃.projector k (Y ∘ j₃) r),
          L (xa ⊗ₜ x₃) ∈ LinearMap.range (T₁.projector k (Y ∘ circleDisc _ ∘ t₁) r)) ∧
      (∀ [Finite ι] {Γa : Set Ka.OrdEdge} {Γ₃ : Set K₃.OrdEdge},
        IsHangingCircle Ua.toMap Γa (Sum.inr aA) (va aA) →
        IsHangingCircle U₃.toMap Γ₃ (Sum.inr cA) (v₃ cA) →
        IsFullSpine Ua.toMap (Set.range Sum.inl) Γa →
        IsFullSpine U₃.toMap (Set.range Sum.inl) Γ₃ →
        IsSphereSpine Ua.toMap (Set.range Sum.inl) Γa →
        IsSphereSpine U₃.toMap (Set.range Sum.inl) Γ₃ →
        ∃ Γ₁, IsJoinedSpine T₁ Γ₁ i Ua Γa aA (iW ∘ a) U₃ Γ₃ cA i₃ ∧
          (IsHangingCircle U₃.toMap Γ₃ (Sum.inr cB) (v₃ cB) →
            IsHangingCircle T₁.toMap Γ₁ (Sum.inr c) (v₁ c))) ∧
      (∀ {Rm : Type} [Finite Rm] {κ : Type} [Fintype κ] {S : BandShape C Rm κ}
        {Γ : Set K.OrdEdge} {jT : Rm → K.Dart} {disc : κ → K.OrdTriangle ⊕ ι}
        (h : IsBandIn S T.toMap T.orientation T.base (T.colours (Y ∘ Sum.inl)) Γ jT disc)
        (hs : h.cutRim.IsCutSphere k C T.orientation T.base) (_ : Rm)
        (_ : ∀ d : K.Dart, T.toMap.edge d ∈ Γ → ({d.1.1, d.1.2} : Finset (Fin n)) ∈ K₀.faces ∨
          d.1 = (gA (mk jA), gR (mk jA)) ∨ d.1 = (gR (mk jA), gA (mk jA)) ∨
          d.1 = (gA (mk jB), gR (mk jB)) ∨ d.1 = (gR (mk jB), gA (mk jB))),
        ∃ (Γ' : Set ((Kb.OrdEdge ⊕ K₁.OrdEdge) ⊕ PUnit.{1}))
          (j' : Rm → (Kb.Dart ⊕ K₁.Dart) ⊕ Bool)
          (disc' : κ → {f : (Kb.OrdTriangle ⊕ ιb) ⊕ (K₁.OrdTriangle ⊕ ι₁) //
            f ≠ Sum.inr (Sum.inr c)})
          (h' : IsBandIn S (tubeMap (sumMap Ub.toMap T₁.toMap) ⟨sumBase Ub.base.1 T₁.base.1,
              face_sumBase Ub.base.2 T₁.base.2⟩
              (Sum.inl_ne_inr (a := Sum.inr bB) (b := Sum.inr c)))
            (tubeOrientation _ (sumOrientation Ub.orientation T₁.orientation) Sum.inl_ne_inr)
            (tubeBase _ _ Sum.inl_ne_inr)
            (tubeColours (Sum.inl (Sum.inr bB)) (Sum.inr (Sum.inr c))
              (Sum.elim (Ub.colours (Y ∘ jW ∘ pb)) (T₁.colours (Y ∘ circleDisc _ ∘ t₁))))
            Γ' j' disc')
          (hs' : h'.cutRim.IsCutSphere k C _ _),
          (∀ (z : (Kb.Dart ⊕ K₁.Dart) ⊕ Bool) (d : K.Dart),
            d.1 = Sum.elim (Sum.elim (fun x => (iW (b x.1.1), iW (b x.1.2)))
                fun x => (i x.1.1, i x.1.2))
              (fun e => bif e then (gR (mk jB), gA (mk jB)) else (gA (mk jB), gR (mk jB))) z →
            (Sum.map (Sum.map Ub.toMap.edge T₁.toMap.edge) (fun _ => PUnit.unit) z ∈ Γ' ↔
              T.toMap.edge d ∈ Γ)) ∧
            (∀ x, (jT x).1 = Sum.elim (Sum.elim (fun x => (iW (b x.1.1), iW (b x.1.2)))
                fun x => (i x.1.1, i x.1.2))
              (fun e => bif e then (gR (mk jB), gA (mk jB)) else (gA (mk jB), gR (mk jB)))
                (j' x)) ∧
            ∀ g θ w (xa : Ua.space k (Y ∘ jW ∘ pa)) (xb : Ub.space k (Y ∘ jW ∘ pb))
              (x₃ : U₃.space k (Y ∘ j₃)),
              h.bandFunctional hs g θ r.1 w (hI.insertion k r hmk T U sh o hsh Y π
                  (hU.spaceUnion k Y (hW.spaceUnion k (Y ∘ jW) (xa ⊗ₜ xb) ⊗ₜ x₃))) =
                h'.bandNet hs' g θ r w
                  (tubeNet (sumOrientation Ub.orientation T₁.orientation) Sum.inl_ne_inr
                    (Sum.elim (Ub.colours (Y ∘ jW ∘ pb)) (T₁.colours (Y ∘ circleDisc _ ∘ t₁))) k
                    rfl rfl (castPairing (congrArg Y hbB) (congrArg Y hc) (π jB)) r
                    (netUnion (isUnion_sumMap Ub.orientation T₁.orientation Ub.base.1 T₁.base.1)
                      (Y := leftDualColours (Sum.elim (Ub.colours (Y ∘ jW ∘ pb))
                        (T₁.colours (Y ∘ circleDisc _ ∘ t₁))))
                      (fun _ => rfl) (fun _ => rfl) k
                      (stateNetEquiv k Ub.toMap Ub.orientation Ub.base
                        (Ub.colours (Y ∘ jW ∘ pb)) r xb)
                      (stateNetEquiv k T₁.toMap T₁.orientation T₁.base
                        (T₁.colours (Y ∘ circleDisc _ ∘ t₁)) r (L (xa ⊗ₜ x₃)))))) ∧
      ∀ {Rm : Type} [Finite Rm] {κ : Type} [Fintype κ] {S : BandShape C Rm κ}
        {Γ : Set K₁.OrdEdge} {jT : Rm → K₁.Dart} {disc : κ → K₁.OrdTriangle ⊕ ι₁}
        (h : IsBandIn S T₁.toMap T₁.orientation T₁.base (T₁.colours (Y ∘ circleDisc _ ∘ t₁))
          Γ jT disc)
        (hs : h.cutRim.IsCutSphere k C T₁.orientation T₁.base) (_ : Rm)
        (_ : ∀ d : K₁.Dart, T₁.toMap.edge d ∈ Γ →
          ({i d.1.1, i d.1.2} : Finset (Fin n)) ∈ K₀.faces ∨
          (i d.1.1, i d.1.2) = (gA (mk jA), gR (mk jA)) ∨
          (i d.1.1, i d.1.2) = (gR (mk jA), gA (mk jA))),
        ∃ (Γ' : Set ((Ka.OrdEdge ⊕ K₃.OrdEdge) ⊕ PUnit.{1}))
          (j' : Rm → (Ka.Dart ⊕ K₃.Dart) ⊕ Bool)
          (disc' : κ → {f : (Ka.OrdTriangle ⊕ ιa) ⊕ (K₃.OrdTriangle ⊕ ι₃) //
            f ≠ Sum.inr (Sum.inr cA)})
          (h' : IsBandIn S (tubeMap (sumMap Ua.toMap U₃.toMap) ⟨sumBase Ua.base.1 U₃.base.1,
              face_sumBase Ua.base.2 U₃.base.2⟩
              (Sum.inl_ne_inr (a := Sum.inr aA) (b := Sum.inr cA)))
            (tubeOrientation _ (sumOrientation Ua.orientation U₃.orientation) Sum.inl_ne_inr)
            (tubeBase _ _ Sum.inl_ne_inr)
            (tubeColours (Sum.inl (Sum.inr aA)) (Sum.inr (Sum.inr cA))
              (Sum.elim (Ua.colours (Y ∘ jW ∘ pa)) (U₃.colours (Y ∘ j₃)))) Γ' j' disc')
          (hs' : h'.cutRim.IsCutSphere k C _ _),
          (∀ (z : (Ka.Dart ⊕ K₃.Dart) ⊕ Bool) (d : K₁.Dart),
            (i d.1.1, i d.1.2) = Sum.elim (Sum.elim (fun x => (iW (a x.1.1), iW (a x.1.2)))
                fun x => (i₃ x.1.1, i₃ x.1.2))
              (fun e => bif e then (gR (mk jA), gA (mk jA)) else (gA (mk jA), gR (mk jA))) z →
            (Sum.map (Sum.map Ua.toMap.edge U₃.toMap.edge) (fun _ => PUnit.unit) z ∈ Γ' ↔
              T₁.toMap.edge d ∈ Γ)) ∧
            (∀ x, (i (jT x).1.1, i (jT x).1.2) =
              Sum.elim (Sum.elim (fun x => (iW (a x.1.1), iW (a x.1.2)))
                fun x => (i₃ x.1.1, i₃ x.1.2))
              (fun e => bif e then (gR (mk jA), gA (mk jA)) else (gA (mk jA), gR (mk jA)))
                (j' x)) ∧
            ∀ g θ w (xa : Ua.space k (Y ∘ jW ∘ pa)) (x₃ : U₃.space k (Y ∘ j₃)),
              h.bandFunctional hs g θ r.1 w (L (xa ⊗ₜ x₃)) =
                h'.bandNet hs' g θ r w
                  (tubeNet (sumOrientation Ua.orientation U₃.orientation) Sum.inl_ne_inr
                    (Sum.elim (Ua.colours (Y ∘ jW ∘ pa)) (U₃.colours (Y ∘ j₃))) k
                    rfl rfl (castPairing (congrArg Y haA) (congrArg Y hcA) (π jA)) r
                    (netUnion (isUnion_sumMap Ua.orientation U₃.orientation Ua.base.1 U₃.base.1)
                      (Y := leftDualColours (Sum.elim (Ua.colours (Y ∘ jW ∘ pa))
                        (U₃.colours (Y ∘ j₃))))
                      (fun _ => rfl) (fun _ => rfl) k
                      (stateNetEquiv k Ua.toMap Ua.orientation Ua.base
                        (Ua.colours (Y ∘ jW ∘ pa)) r xa)
                      (stateNetEquiv k U₃.toMap U₃.orientation U₃.base
                        (U₃.colours (Y ∘ j₃)) r x₃))) := by
  classical
  -- the second grouping, on the first stage
  obtain ⟨n₁, K₅, P₅, v₅, S₅, b₂, b₃, i, hb, hd, hb₂, hb₃⟩ := hU.exists_regroup hW.symm
  let e := Equiv.ofBijective _ (hI.bijective_disc_empty hmk T sh o hsh)
  have hKe : bandComplex K K₀ gA gR col ((∅ : Finset J) : Set J) = bandComplex K K₀ gA gR col ∅ :=
    congrArg (bandComplex K K₀ gA gR col) Finset.coe_empty
  have hPe : bandOrientation K P K₀ gA gR col ((∅ : Finset J) : Set J) =
      bandOrientation K P K₀ gA gR col ∅ :=
    congrArg (bandOrientation K P K₀ gA gR col) Finset.coe_empty
  have R' : IsRelabelling U ((hI.stages hmk T sh o hsh).closure ∅) (Equiv.refl _) e.symm :=
    IsRelabelling.of_marked_eq U _ hKe hPe _ fun x => by
      obtain ⟨c, rfl⟩ := e.surjective x
      rw [e.symm_apply_apply]
      rcases c with c | c <;> rfl
  have hV₀ := (Surfaces.isDisjointUnion_rename hd R' hKe hPe).symm
  have hdisc : ∀ x, (hI.stages hmk T sh o hsh).disc ∅ (e.symm x) = x := e.apply_symm_apply
  -- the band of the first circle
  have hins : ({jA} : Finset J) = insert jA ∅ := (insert_empty_eq jA).symm
  let A := ((hI.stages hmk T sh o hsh).nonempty_band jA (Finset.notMem_empty jA) hins).some
  have hga : ∀ u, col u = jA → gA u ∈ Set.range i ∧ gR u ∈ Set.range i := fun u hu => by
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hrim u hu
    exact ⟨⟨b₂ x, (congrFun hb₂ x).trans hx⟩, ⟨b₃ y, (congrFun hb₃ y).trans hy⟩⟩
  have hside : ∀ q, (Fin.addCases gR gA : Fin (N + N) → Fin n) (o jA q) ∈ Set.range i := by
    intro q
    rcases (hsh jA).mem_circles q with ⟨l, hl⟩ | ⟨l, hl⟩ <;> rw [← hl]
    · simp only [bandX, Fin.addCases_right]
      refine (hga _ ?_).1
      rw [← IsBanded.col_iterate hI.col_nxt _ l, (iterate_symm_iterate nxt _ l).2, hmk]
    · simp only [bandY, Fin.addCases_left]
      exact (hga _ ((IsBanded.col_iterate hI.col_nxt _ l).trans (hmk jA))).2
  have hfst : A.fst = e.symm (Sum.elim (jW ∘ pa) j₃ (Sum.inl aA)) :=
    (hI.stages hmk T sh o hsh).injective_disc ∅
      (A.disc_fst.trans ((hdisc _).trans haA).symm)
  have hsnd : A.snd = e.symm (Sum.elim (jW ∘ pa) j₃ (Sum.inr cA)) :=
    (hI.stages hmk T sh o hsh).injective_disc ∅
      (A.disc_snd.trans ((hdisc _).trans hcA).symm)
  have hband := A.isBandClosure
  rw [hfst, hsnd] at hband
  obtain ⟨ι₁, t₁, t₂, v₁, T₁, hV₁, hkeep⟩ := IsBandClosure.exists_split
    (j₁ := e.symm ∘ Sum.elim (jW ∘ pa) j₃) (a₁ := Sum.inl aA) (b₁ := Sum.inr cA) hband hV₀
    fun x => by
    rw [A.side_eq x]
    exact ⟨hside _, hside _⟩
  have ht₂ : ∀ x, circleDisc _ (t₂ x) = jW (pb x) := fun x =>
    (congrFun A.disc_comp (t₂ x)).symm.trans
      ((congrArg ((hI.stages hmk T sh o hsh).disc ∅) (hkeep x)).trans (hdisc _))
  obtain ⟨c, hc⟩ : ∃ c, circleDisc _ (t₁ c) = rimDisc jB false := by
    obtain ⟨c | x, hx⟩ := hV₁.discs.2 (Sum.inr (⟨jB, by simpa using hne.symm⟩, false))
    · exact ⟨c, congrArg (circleDisc _) hx⟩
    · refine absurd ((hU.discs.1 (a₁ := Sum.inl (pb x)) (a₂ := Sum.inr cB) ?_)) Sum.inl_ne_inr
      exact ((ht₂ x).symm.trans (congrArg (circleDisc _) hx)).trans hcB.symm
  have he₂ : (hI.stages hmk T sh o hsh).disc {jA} ∘ t₂ =
      (hI.stages hmk T sh o hsh).disc ∅ ∘ e.symm ∘ jW ∘ pb :=
    funext fun x => (ht₂ x).trans (hdisc _).symm
  obtain ⟨side₁, cut₁, A₁, hside₁, hcut, hA₁⟩ := A.exists_part (a₁ := Sum.inl aA)
    (b₁ := Sum.inr cA) k r
    ((hI.stages hmk T sh o hsh).spokes_ne jA) ((hI.stages hmk T sh o hsh).mem_faces jA)
    ((hI.stages hmk T sh o hsh).exists_mem_word jA) ((hI.stages hmk T sh o hsh).word_ne jA)
    ((hI.stages hmk T sh o hsh).injective_disc ∅) hV₀ hV₁
    ((hdisc _).trans haA) ((hdisc _).trans hcA) he₂
  have hS₅ : (fun x => Y (Sum.elim (jW ∘ pa) j₃ x)) =
      Y ∘ (hI.stages hmk T sh o hsh).disc ∅ ∘ e.symm ∘ Sum.elim (jW ∘ pa) j₃ :=
    funext fun x => (congrArg Y (hdisc _)).symm
  let L : TensorProduct k (Ua.space k (Y ∘ jW ∘ pa)) (U₃.space k (Y ∘ j₃)) →ₗ[k]
      T₁.space k (Y ∘ circleDisc _ ∘ t₁) :=
    A₁.map k r ((hI.stages hmk T sh o hsh).spokes_ne jA) Y (π jA) ∘ₗ
      spaceCast k S₅ hS₅ ∘ₗ hb.spaceUnion k (fun x => Y (Sum.elim (jW ∘ pa) j₃ x))
  -- the second circle in the banded surface
  have hm : i (v₁ c) = i₃ (v₃ cB) := by
    have h₁ := marked_of_part hU.right cB
    rw [hcB] at h₁
    have h₂ := marked_of_part hV₁.left c
    rw [show t₁ c = Sum.inr (⟨jB, by simpa using hne.symm⟩, false) from
      injective_circleDisc _ hc] at h₂
    exact h₂.symm.trans h₁
  obtain ⟨hside₃, hface₃⟩ := face_kept_disc_iff A₁
    (((hI.stages hmk T sh o hsh).injective_disc ∅).comp fun x y e' =>
      Sum.inl_injective (hV₀.discs.1 (a₁ := Sum.inl x) (a₂ := Sum.inl y) e'))
    hb (e := c) (e₂ := cB) (hc.trans (hcB.symm.trans (hdisc _).symm))
    hd.right.strictMono.injective (fun x => congrFun hb₃ x)
  refine ⟨n₁, ι₁, _, _, v₁, T₁, i, t₁, t₂, c, hV₁, hc, ht₂, hm, hside₃, hface₃, L,
    fun xa hxa x₃ hx₃ => ?_, ?_, ?_, ?_⟩
  · exact map_spaceUnion_mem_range r A₁ ((hI.stages hmk T sh o hsh).spokes_ne jA) hb Y hS₅
      (π jA) hxa hx₃
  · intro _ Γa Γ₃ Ha H₃ hfa hf₃ hsa hs₃
    have hi := hd.right.strictMono.injective
    have hinj : Injective (Sum.elim (jW ∘ pa) j₃) := fun x y e' =>
      Sum.inl_injective (hV₀.discs.1 (a₁ := Sum.inl x) (a₂ := Sum.inl y) (congrArg e.symm e'))
    have : Finite J := inferInstance
    have : Finite ιa := Finite.of_injective _ (hinj.comp Sum.inl_injective)
    have : Finite ι₃ := Finite.of_injective _ (hinj.comp Sum.inr_injective)
    have : Finite ((hI.stages hmk T sh o hsh).Disc {jA}) :=
      inferInstanceAs (Finite (ι ⊕ {j : J // j ∉ ((({jA} : Finset J)) : Set J)} × Bool))
    have : Finite ι₁ := Finite.of_injective t₁ fun x y e' =>
      Sum.inl_injective (hV₁.discs.1 (a₁ := Sum.inl x) (a₂ := Sum.inl y) e')
    have hmA : iW (a (va aA)) = gA (mk jA) := by
      have hp := marked_of_part hU.left (pa aA)
      rw [haA, marked_of_part hW.left aA] at hp
      exact hp.symm
    have hmC : i₃ (v₃ cA) = gR (mk jA) := by
      have hp := marked_of_part hU.right cA
      rw [hcA] at hp
      exact hp.symm
    obtain ⟨Γ₁, hΓ₁, hhang⟩ := exists_joinedSpine_stageBand A₁
      (((hI.stages hmk T sh o hsh).injective_disc ∅).comp fun x y e' =>
        Sum.inl_injective (hV₀.discs.1 (a₁ := Sum.inl x) (a₂ := Sum.inl y) e'))
      hb ((hdisc _).trans haA) ((hdisc _).trans hcA)
      (hi.prodMap hi (hcut.symm.trans (Prod.ext (hmA.symm.trans (congrFun hb₂ _).symm)
        (hmC.symm.trans (congrFun hb₃ _).symm))))
      (fun x => (exists_sides_start (hsh jA) x.1.1).imp fun y => And.imp_right fun e' => hi <|
        (congrArg Prod.fst (hside₁ y)).symm.trans
          (Eq.trans (congrArg (fun q => (Fin.addCases gR gA : Fin (N + N) → Fin n) (o jA q)) e' :)
            (congrArg Prod.fst (hside₁ x))))
      hi (fun x => congrFun hb₂ x) (fun x => congrFun hb₃ x) Ha H₃ hfa hf₃ hsa hs₃
    refine ⟨Γ₁, hΓ₁, hhang cB c (fun e' => hne ?_) (hc.trans (hcB.symm.trans (hdisc _).symm))⟩
    exact congrArg Subtype.val (congrArg Prod.fst (Sum.inr_injective
      ((hcA.symm.trans (congrArg j₃ e'.symm)).trans hcB)))
  · intro Rm _ κ _ S Γ jT disc h hs b₀ hΓ
    obtain ⟨Γ', j', disc', h', hs', hΓ', hj', hval⟩ := exists_band_tube_insertion r hI hmk T U sh o
      hsh Y π hr jB {jA} (by simpa using hne.symm)
      (Finset.ext fun j => by rcases hall j with rfl | rfl <;> simp) hV₁.symm
      ((ht₂ bB).trans hbB) hc h hs b₀
      (fun d hd => by
        have hrimA : ∀ x y, (x, y) = (gA (mk jA), gR (mk jA)) ∨
            (x, y) = (gR (mk jA), gA (mk jA)) → ∀ z ∈ ({x, y} : Finset (Fin n)),
            IsOnRim gA gR col jA z := by
          intro x y hxy z hz
          rcases Finset.mem_insert.1 hz with rfl | hz
          · rcases hxy with e | e <;> cases e
            exacts [⟨_, hmk jA, Or.inl rfl⟩, ⟨_, hmk jA, Or.inr rfl⟩]
          · obtain rfl := Finset.mem_singleton.1 hz
            rcases hxy with e | e <;> cases e
            exacts [⟨_, hmk jA, Or.inr rfl⟩, ⟨_, hmk jA, Or.inl rfl⟩]
        rcases hΓ d hd with hf | hf | hf | hf
        · exact Or.inl ⟨d.2.2, Or.inl hf⟩
        · exact Or.inl ⟨d.2.2, Or.inr ⟨jA, by simp, hrimA _ _ (Or.inl hf)⟩⟩
        · exact Or.inl ⟨d.2.2, Or.inr ⟨jA, by simp, hrimA _ _ (Or.inr hf)⟩⟩
        · exact Or.inr hf)
      (Y₁ := Y ∘ jW ∘ pb) (Y₂ := Y ∘ circleDisc _ ∘ t₁)
      (funext fun x => (congrArg Y (ht₂ x)).symm) rfl
    refine ⟨Γ', j', disc', h', hs', hΓ', hj', fun g θ w xa xb x₃ =>
      hval g θ w _ xb (L (xa ⊗ₜ x₃)) ?_⟩
    -- the parts in the other grouping
    subst hb₃
    have hgroup : hU.spaceUnion k Y (hW.spaceUnion k (Y ∘ jW) (xa ⊗ₜ xb) ⊗ₜ x₃) =
        hd.spaceUnion k Y (xb ⊗ₜ hb.spaceUnion k (fun x => Y (Sum.elim (jW ∘ pa) j₃ x))
          (xa ⊗ₜ x₃)) := by
      rw [← hW.spaceUnion_symm k (Y ∘ jW) xa xb]
      have h₁ := IsDisjointUnion.spaceUnion_assoc hW.symm hb hd rfl hb₂.symm rfl rfl k Y hU xb
        xa x₃
      -- the unions are compared as they stand
      generalize @IsDisjointUnion.spaceUnion.{w, v, u} = su at h₁ ⊢
      exact h₁
    rw [hgroup]
    have h₂ := family_singleton_spaceUnion r (hI.stages hmk T sh o hsh) hr jA hins
      (hI.bijective_disc_empty hmk T sh o hsh) (hI.isRelabelling_empty hmk T U sh o hsh) hd hV₀
      (fun x => hdisc _) (fun x => hdisc _) hV₁ he₂ A₁ hA₁ Y π
      (funext fun x => (congrArg Y (ht₂ x)).symm) hS₅ xb
      (hb.spaceUnion k (fun x => Y (Sum.elim (jW ∘ pa) j₃ x)) (xa ⊗ₜ x₃))
    simp only [L] at h₂ ⊢
    generalize @BandStages.family.{w, v, u} = fam at h₂ ⊢
    generalize @StageBand.map.{w, v, u} = m at h₂ ⊢
    generalize @IsRelabelling.relabel.{w, v, u} = rel at h₂ ⊢
    generalize @IsDisjointUnion.spaceUnion.{w, v, u} = su at h₂ ⊢
    exact h₂
  · intro Rm _ κ _ S Γ jT disc h hs b₀ hΓ
    have hcutA : Prod.map i i cut₁ = (gA (mk jA), gR (mk jA)) := hcut.symm
    obtain ⟨Γ', j', disc', h', hs', hΓ', hj', hval⟩ := exists_band_tube_stageBand r hr A₁
      ((hI.stages hmk T sh o hsh).spokes_ne jA)
      (((hI.stages hmk T sh o hsh).injective_disc ∅).comp fun x y e' =>
        Sum.inl_injective (hV₀.discs.1 (a₁ := Sum.inl x) (a₂ := Sum.inl y) e'))
      hb (a₁ := aA) (b₂ := cA) ((hdisc _).trans haA) ((hdisc _).trans hcA) Y h hs b₀
      (fun d hd' => by
        have hi := hd.right.strictMono.injective
        rcases hΓ d hd' with hf | hf | hf
        · refine Or.inl ?_
          have hK : ({d.1.1, d.1.2} : Finset (Fin n₁)).image i ∈
              (bandComplex K K₀ gA gR col ∅).faces := by
            rw [Finset.image_insert, Finset.image_singleton]
            exact ⟨hI.le _ hf, Or.inl hf⟩
          rcases hd.cover _ hK with ⟨s, hs', he⟩ | ⟨s, hs', he⟩
          · obtain ⟨y, hy⟩ := (Kb.isRelLowerSet_faces hs').1
            obtain ⟨z, -, hz⟩ := Finset.mem_image.1
              (he ▸ Finset.mem_image_of_mem (iW ∘ b) hy)
            exact absurd hz.symm (hd.disjoint y z)
          · rwa [← Finset.image_injective hi he]
        · exact Or.inr (Or.inl (hi.prodMap hi (hf.trans hcutA.symm)))
        · exact Or.inr (Or.inr (hi.prodMap hi (hf.trans (congrArg Prod.swap hcutA).symm))))
      (Y₁ := Y ∘ jW ∘ pa) (Y₂ := Y ∘ j₃) (funext fun x => (congrArg Y (hdisc _)).symm)
      (funext fun x => (congrArg Y (hdisc _)).symm) (π jA)
    have hback : ∀ z : (Ka.Dart ⊕ K₃.Dart) ⊕ Bool,
        Prod.map i i (Sum.elim (Sum.elim (fun x => (b₂ x.1.1, b₂ x.1.2))
            fun x => (b₃ x.1.1, b₃ x.1.2)) (fun e => bif e then cut₁.swap else cut₁) z) =
          Sum.elim (Sum.elim (fun x => (iW (a x.1.1), iW (a x.1.2)))
              fun x => (i₃ x.1.1, i₃ x.1.2))
            (fun e => bif e then (gR (mk jA), gA (mk jA)) else (gA (mk jA), gR (mk jA))) z := by
      rintro ((x | x) | (_ | _))
      exacts [Prod.ext (congrFun hb₂ _) (congrFun hb₂ _),
        Prod.ext (congrFun hb₃ _) (congrFun hb₃ _), hcutA, congrArg Prod.swap hcutA]
    have hi := hd.right.strictMono.injective
    refine ⟨Γ', j', disc', h', hs', fun z d hzd => hΓ' z d ?_, fun x => ?_, fun g θ w xa x₃ => ?_⟩
    · exact hi.prodMap hi (hzd.trans (hback z).symm)
    · exact (congrArg (Prod.map i i) (hj' x)).trans (hback (j' x))
    refine Eq.trans ?_ (hval g θ w xa x₃)
    refine congrArg (h.bandFunctional hs g θ r.1 w) ?_
    refine congrArg (A₁.map k r ((hI.stages hmk T sh o hsh).spokes_ne jA) Y (π jA)) ?_
    exact spaceCast_spaceUnion k hb (Y := fun x => Y (Sum.elim (jW ∘ pa) j₃ x)) hS₅ xa x₃

end ShortProofs.TuraevViroExtended

end
