/-
Bands between several pairs of discs, one after the other.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandRange

/-!
# Bands along several circles

A map from the states of a surface to those of the surface with finitely many pairs of its discs
joined is an insertion when it commutes with the operators of the cylinders, is natural in the
colours of all discs through the pairings, and adds up, over all families of colours that glue
circles bijectively, to a bijection of the images of these operators.  The identity is an
insertion along no pairs, and a band between two further discs after an insertion is one along
one pair more.

## Main definitions

* `TuraevViro.Excision.spaceCast`: the states at equal colours.
* `TuraevViro.Excision.castPairing`: a pairing read at equal colours.
* `TuraevViro.Excision.IsInsertion`: the properties of an insertion along pairs of discs.

## Main results

* `TuraevViro.Excision.isInsertion_id`: no pairs.
* `TuraevViro.Excision.IsInsertion.comp_bandMap`: **one pair more.**
-/

universe s w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex
open StringNet (extendedStateSpace)
open ShortProofs.TuraevViroExtended
open scoped TensorProduct DirectSum

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

section Sums

variable {k : Type w} [Field k] {I : Type s} [Fintype I] [DecidableEq I] {M : I → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] {N : Type*} [AddCommGroup N] [Module k N]

/-- A bijection from the image in a finite direct sum, read on families of summands. -/
theorem bijOn_sum_of_toModule (φ : ∀ i, M i →ₗ[k] N) (p : ∀ i, M i →ₗ[k] M i) {q : Set N}
    (h : Set.BijOn (DirectSum.toModule k I N φ) (LinearMap.range (DirectSum.lmap p)) q) :
    Set.BijOn (fun f : ∀ i, M i => ∑ i, φ i (f i)) {f | ∀ i, f i ∈ LinearMap.range (p i)} q := by
  let e := DirectSum.linearEquivFunOnFintype k I M
  have he : ∀ f, DirectSum.toModule k I N φ (e.symm f) = ∑ i, φ i (f i) := fun f => by
    have : e.symm f = ∑ i, DirectSum.lof k I M i (f i) := e.injective (by
      rw [e.apply_symm_apply, map_sum]
      funext j
      simp [e, DirectSum.linearEquivFunOnFintype_lof])
    rw [this, map_sum]
    exact Finset.sum_congr rfl fun i _ => DirectSum.toModule_lof k i _
  have hmem : ∀ f, (∀ i, f i ∈ LinearMap.range (p i)) ↔
      e.symm f ∈ LinearMap.range (DirectSum.lmap p) := fun f => by
    constructor
    · intro hf
      choose y hy using hf
      refine ⟨e.symm y, e.injective (funext fun i => ?_)⟩
      rw [e.apply_symm_apply]
      change DirectSum.lmap p (e.symm y) i = f i
      rw [DirectSum.lmap_apply]
      exact (congrArg (p i) (congrFun (e.apply_symm_apply y) i)).trans (hy i)
    · rintro ⟨y, hy⟩ i
      refine ⟨y i, ?_⟩
      rw [← DirectSum.lmap_apply, hy]
      exact congrFun (e.apply_symm_apply f) i
  refine ⟨fun f hf => ?_, fun f hf g hg hfg => ?_, fun z hz => ?_⟩
  · change ∑ i, φ i (f i) ∈ q
    rw [← he]
    exact h.mapsTo ((hmem f).1 hf)
  · exact e.symm.injective (h.injOn ((hmem f).1 hf) ((hmem g).1 hg)
      (((he f).trans hfg).trans (he g).symm))
  · obtain ⟨y, hy, rfl⟩ := h.surjOn hz
    refine ⟨e y, (hmem _).2 (by rwa [e.symm_apply_apply]), ?_⟩
    exact (he (e y)).symm.trans (by rw [e.symm_apply_apply])

end Sums

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A pairing read at equal colours. -/
def castPairing {y₁ y₂ z₁ z₂ : Center C} (h₁ : y₁ = z₁) (h₂ : y₂ = z₂)
    (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C)) : y₂ ⊗ y₁ ⟶ 𝟙_ (Center C) :=
  eqToHom (congrArg₂ (fun y y' => y ⊗ y') h₂ h₁) ≫ π

/-- Pairings that glue circles bijectively still do so read at equal colours. -/
theorem bijective_tubeGlue_castPairing (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] {I : Type*}
    {y₁ y₂ z₁ z₂ : I → Center C} (h₁ : ∀ i, y₁ i = z₁ i) (h₂ : ∀ i, y₂ i = z₂ i)
    (π : ∀ i, z₂ i ⊗ z₁ i ⟶ 𝟙_ (Center C)) {A B : C}
    (h : Function.Bijective (tubeGlue k z₁ z₂ (fun i => (π i).f) A B)) :
    Function.Bijective
      (tubeGlue k y₁ y₂ (fun i => (castPairing (h₁ i) (h₂ i) (π i)).f) A B) := by
  obtain rfl : y₁ = z₁ := funext h₁
  obtain rfl : y₂ = z₂ := funext h₂
  simpa [castPairing] using h

end Pairing

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n₀ n n' : ℕ} {ι₀ ι ι' α J' : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- The states of a triangulated surface at equal colours of its discs. -/
def spaceCast (T : DiscClosure K P v) {Y Y' : ι → Center C} (h : Y = Y') :
    T.space k Y →ₗ[k] T.space k Y' :=
  h.rec LinearMap.id

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- Equal state spaces at equal colours: the isomorphism between them is `spaceCast`. -/
theorem hom_eqToHom_colours (T : DiscClosure K P v) {Y Y' : ι → Center C} (h : Y = Y') :
    (eqToHom (congrArg (extendedStateSpace k C T.toMap T.orientation T.base)
      (congrArg T.colours h))).hom = spaceCast k T h := by
  subst h
  rfl

variable (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- Maps from the states of `U` to those of `T`, one for colours of the discs of `U` and pairings
of the colours at the pairs `A`, `B`, the discs of `T` being the discs `j` of `U`, that commute
with the cylinders, are natural, and glue the images of the cylinders bijectively. -/
structure IsInsertion {Q : Type} (U : DiscClosure K₀ P₀ v₀) (T : DiscClosure K P v)
    (A B : Q → ι₀) (j : ι → ι₀)
    (ins : ∀ Y : ι₀ → Center C, (∀ q, Y (B q) ⊗ Y (A q) ⟶ 𝟙_ (Center C)) →
      (U.space k Y →ₗ[k] T.space k (Y ∘ j))) : Prop where
  injective : Function.Injective j
  projector_comp : ∀ Y π, T.projector k (Y ∘ j) r ∘ₗ ins Y π = ins Y π ∘ₗ U.projector k Y r
  natural : ∀ {Y Y' : ι₀ → Center C} (g : ∀ d, Y d ⟶ Y' d) π π',
    (∀ q, ((g (B q)).f ⊗ₘ (g (A q)).f) ≫ (π' q).f = (π q).f) →
      T.colourMap k (fun c => g (j c)) ∘ₗ ins Y π = ins Y' π' ∘ₗ U.colourMap k g
  bijOn : ∀ {I : Type s} [Finite I] [Fintype (Q → I)] (z₁ z₂ : I → Center C)
    (π : ∀ i, z₂ i ⊗ z₁ i ⟶ 𝟙_ (Center C)),
    (∀ A' B' : C, Function.Bijective (tubeGlue k z₁ z₂ (fun i => (π i).f) A' B')) →
    ∀ (Y : (Q → I) → ι₀ → Center C) (Y' : ι → Center C)
      (ha : ∀ l q, Y l (A q) = z₁ (l q)) (hb : ∀ l q, Y l (B q) = z₂ (l q))
      (hY : ∀ l, Y l ∘ j = Y'),
    Set.BijOn (fun x : ∀ l, U.space k (Y l) => ∑ l, spaceCast k T (hY l)
        (ins (Y l) (fun q => castPairing (ha l q) (hb l q) (π (l q))) (x l)))
      {x | ∀ l, x l ∈ LinearMap.range (U.projector k (Y l) r)}
      (LinearMap.range (T.projector k Y' r))

/-- **No pairs:** the identity is an insertion. -/
theorem isInsertion_id {Q : Type} [IsEmpty Q] (U : DiscClosure K₀ P₀ v₀) (A B : Q → ι₀) :
    IsInsertion.{s} k r U U A B id fun (_ : ι₀ → Center C) _ => LinearMap.id where
  injective := Function.injective_id
  projector_comp _ _ := rfl
  natural _ _ _ _ := rfl
  bijOn {I} _ _ z₁ z₂ π _ Y Y' ha hb hY := by
    obtain rfl : Y default = Y' := hY default
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => funext fun l => ?_, fun z hz => ?_⟩
    · simp only [Fintype.sum_unique]
      exact hx default
    · obtain rfl : l = default := Subsingleton.elim _ _
      simpa [Fintype.sum_unique, spaceCast] using hxy
    · refine ⟨fun l => spaceCast k U (by rw [Subsingleton.elim l default]) z, fun l => ?_, ?_⟩
      · obtain rfl : l = default := Subsingleton.elim _ _
        exact hz
      · simp only [Fintype.sum_unique]
        rfl

variable {word : J' → List α} {L : List α} {Pl : MergePlan word L} {U : DiscClosure K₀ P₀ v₀}
  {T : DiscClosure K P v} {T' : DiscClosure K' P' v'} {a b : ι} {jb : ι' → ι} {emb : α → K'.Dart}
  {cell : J' → K'.OrdTriangle} {ιD : K.Dart ⊕ Bool → K'.Dart}
  {keep : {f : K.OrdTriangle ⊕ ι // f ≠ Sum.inr b} → K'.OrdTriangle ⊕ ι'}
  {em : K.OrdEdge ⊕ PUnit.{1} → K'.OrdEdge}

/-- The joined discs of a band keep no common disc. -/
theorem IsBandGluing.injective_keep_disc (hT : IsBandGluing Pl T T' a b jb emb cell ιD keep em) :
    Function.Injective jb := fun c c' h =>
  Sum.inr_injective ((hT.keep_disc c).symm.trans
    ((congrArg keep (Subtype.ext (congrArg Sum.inr h))).trans (hT.keep_disc c')))

/-- The map of a band at equal colours. -/
theorem IsBandGluing.bandMap_spaceCast (hT : IsBandGluing Pl T T' a b jb emb cell ιD keep em)
    (hs : Pl.spokes ≠ []) {Y Y₁ : ι → Center C} (h : Y = Y₁) {z₁ z₂ : Center C} (h₁ : Y a = z₁)
    (h₂ : Y b = z₂) (h₁' : Y₁ a = z₁) (h₂' : Y₁ b = z₂) (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))
    (x : T.space k Y) :
    hT.bandMap k hs Y₁ r (castPairing h₁' h₂' π) (spaceCast k T h x) =
      spaceCast k T' (congrArg (· ∘ jb) h) (hT.bandMap k hs Y r (castPairing h₁ h₂ π) x) := by
  subst h
  rfl

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- Equal colours compose. -/
theorem spaceCast_spaceCast (T : DiscClosure K P v) {Y Y₁ Y₂ : ι → Center C} (h : Y = Y₁)
    (h' : Y₁ = Y₂) (x : T.space k Y) :
    spaceCast k T h' (spaceCast k T h x) = spaceCast k T (h.trans h') x := by
  subst h h'
  rfl

/-- Equal colours carry the image of the operator of the cylinder to that image. -/
theorem bijOn_spaceCast (T : DiscClosure K P v) {Y Y' : ι → Center C} (h : Y = Y') :
    Set.BijOn (spaceCast k T h) (LinearMap.range (T.projector k Y r))
      (LinearMap.range (T.projector k Y' r)) := by
  subst h
  exact Set.bijOn_id _

open Classical in
/-- **One pair more:** a band between two discs after an insertion. -/
theorem IsInsertion.comp_bandMap {Q : Type} [Finite Q] {A B : Q → ι₀} {j : ι → ι₀}
    {ins : ∀ Y : ι₀ → Center C, (∀ q, Y (B q) ⊗ Y (A q) ⟶ 𝟙_ (Center C)) →
      (U.space k Y →ₗ[k] T.space k (Y ∘ j))}
    (h : IsInsertion.{s} k r U T A B j ins)
    (hT : IsBandGluing Pl T T' a b jb emb cell ιD keep em) (hs : Pl.spokes ≠ []) :
    IsInsertion.{s} k r U T' (fun q : Option Q => q.elim (j a) A)
      (fun q : Option Q => q.elim (j b) B) (j ∘ jb)
      fun Y π => hT.bandMap k hs (Y ∘ j) r (π none) ∘ₗ ins Y fun q => π (some q) where
  injective := h.injective.comp hT.injective_keep_disc
  projector_comp Y π := by
    refine Eq.trans ?_ (congrArg (hT.bandMap k hs (Y ∘ j) r (π none) ∘ₗ ·)
      (h.projector_comp Y fun q => π (some q)))
    exact congrArg (· ∘ₗ ins Y fun q => π (some q))
      (hT.bandMap_comp_projector k r hs (Y ∘ j) (π none))
  natural {Y Y'} g π π' hπ := by
    refine Eq.trans ?_ (congrArg (hT.bandMap k hs (Y' ∘ j) r (π' none) ∘ₗ ·)
      (h.natural g (fun q => π (some q)) (fun q => π' (some q)) fun q => hπ (some q)))
    exact congrArg (· ∘ₗ ins Y fun q => π (some q))
      (hT.colourMap_comp_bandMap k (fun c => g (j c)) r hs (hπ none))
  bijOn {I} _ _ z₁ z₂ π hglue Y Y' ha hb hY := by
    let _ := Fintype.ofFinite I
    let _ := Fintype.ofFinite (Q → I)
    let ext : I × (Q → I) ≃ (Option Q → I) :=
      { toFun := fun p q => q.elim p.1 p.2
        invFun := fun l => (l none, fun q => l (some q))
        left_inv := fun p => rfl
        right_inv := fun l => funext fun q => by cases q <;> rfl }
    let W₀ : ι → Center C := fun c => if hc : ∃ e, jb e = c then Y' hc.choose else 𝟙_ _
    let W : I → ι → Center C := fun i => Function.update (Function.update W₀ b (z₂ i)) a (z₁ i)
    have hab : a ≠ b := fun he => hT.ne (congrArg Sum.inr he)
    have hWa : ∀ i, W i a = z₁ i := fun i => Function.update_self _ _ _
    have hWb : ∀ i, W i b = z₂ i := fun i => by
      simp only [W, Function.update_of_ne hab.symm, Function.update_self]
    have hWoff : ∀ i c, c ≠ a → c ≠ b → W i c = W₀ c := fun i c hca hcb => by
      simp only [W, Function.update_of_ne hca, Function.update_of_ne hcb]
    have hW₀ : W₀ ∘ jb = Y' := funext fun e => by
      have hc : ∃ e', jb e' = jb e := ⟨e, rfl⟩
      exact (dif_pos hc).trans (congrArg Y' (hT.injective_keep_disc hc.choose_spec))
    have hin : ∀ i (l' : Q → I), Y (ext (i, l')) ∘ j = W i := fun i l' => funext fun c => by
      rcases hT.disc_cases c with rfl | rfl | ⟨e, rfl⟩
      · exact (ha (ext (i, l')) none).trans (hWa i).symm
      · exact (hb (ext (i, l')) none).trans (hWb i).symm
      · exact (congrFun (hY (ext (i, l'))) e).trans (((congrFun hW₀ e).symm).trans
          (hWoff i _ (hT.disc_ne e).1 (hT.disc_ne e).2).symm)
    have hband := bijOn_sum_of_toModule _ _ (hT.bijOn_bandSum k hs r hWoff
      (fun i => castPairing (hWa i) (hWb i) (π i)) fun A' B' =>
        bijective_tubeGlue_castPairing k hWa hWb π (hglue A' B'))
    have hm := fun i => h.bijOn z₁ z₂ π hglue (fun l' => Y (ext (i, l'))) (W i)
      (fun l' q => ha (ext (i, l')) (some q)) (fun l' q => hb (ext (i, l')) (some q)) (hin i)
    let m : (∀ l, U.space k (Y l)) → ∀ i, T.space k (W i) := fun x i => ∑ l', spaceCast k T
      (hin i l') (ins (Y (ext (i, l'))) (fun q => castPairing (ha (ext (i, l')) (some q))
        (hb (ext (i, l')) (some q)) (π (l' q))) (x (ext (i, l'))))
    have hmB : Set.BijOn m {x | ∀ l, x l ∈ LinearMap.range (U.projector k (Y l) r)}
        {f | ∀ i, f i ∈ LinearMap.range (T.projector k (W i) r)} := by
      refine ⟨fun x hx i => (hm i).mapsTo fun l' => hx _, fun x hx y hy hxy => funext fun l => ?_,
        fun f hf => ?_⟩
      · obtain ⟨⟨i, l'⟩, rfl⟩ := ext.surjective l
        exact congrFun ((hm i).injOn (x₁ := fun l' => x (ext (i, l')))
          (x₂ := fun l' => y (ext (i, l'))) (fun _ => hx _) (fun _ => hy _) (congrFun hxy i)) l'
      · choose g hg hgf using fun i => (hm i).surjOn (hf i)
        refine ⟨Equiv.piCongrLeft (fun l => (U.space k (Y l) : Type _)) ext fun p => g p.1 p.2,
          fun l => ?_, funext fun i => ?_⟩
        · obtain ⟨⟨i, l'⟩, rfl⟩ := ext.surjective l
          rw [Equiv.piCongrLeft_apply_apply]
          exact hg i l'
        · refine Eq.trans ?_ (hgf i)
          refine Finset.sum_congr rfl fun l' _ => ?_
          rw [Equiv.piCongrLeft_apply_apply]
          rfl
    refine ((bijOn_spaceCast k r T' hW₀).comp (hband.comp hmB)).congr fun x _ => ?_
    refine Eq.trans ?_ (ext.sum_comp _)
    rw [Fintype.sum_prod_type]
    simp only [Function.comp_apply, m, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l' _ => ?_
    refine (congrArg (spaceCast k T' hW₀) ((LinearMap.congr_fun
      (hom_eqToHom_colours k T' (hT.comp_keep_eq hWoff i)) _).trans
        ((congrArg (spaceCast k T' (hT.comp_keep_eq hWoff i))
          (hT.bandMap_spaceCast k r hs (hin i l') (ha (ext (i, l')) none) (hb (ext (i, l')) none)
            (hWa i) (hWb i) (π i) _)).trans (spaceCast_spaceCast k T' _ _ _)))).trans ?_
    exact spaceCast_spaceCast k T' _ _ _

end TuraevViro.Excision
