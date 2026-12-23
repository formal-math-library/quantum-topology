import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Proofs.InvertibleLegs
import Canon.Lemmas.InfinityCat.TensorColimitsComm
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorCalculus

/-!
# Tensor products of cocones

In a symmetric monoidal infinity-category that is compatible with colimits, the pointwise tensor
product of a colimit cocone and of cocones whose legs are invertible is a colimit cocone.

See more: Lurie, *Higher algebra*, Definition 3.1.1.18.

## Main results

* `SatakeTheory.preservesColimitsOfShape_of_isPointwiseTensorOf`
* `SatakeTheory.isColimitCocone_of_isPointwiseTensorOf`
* `SatakeTheory.isColimitCocone_of_isSifted`: over a sifted shape, of colimit cocones.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

variable {E K L : SSet.{u}} {q : E ⟶ NFin.{u}} {n : ℕ}

/-- A functor associated to an edge gives transports of all families. -/
theorem exists_isTransport_comp {S X : SSet.{u}} {p : X ⟶ S} {s t : S _⦋0⦌} {f : Edge s t}
    {F : (fibre p s : SSet.{u}) ⟶ fibre p t} (hF : IsAssociatedFunctor p f F)
    (a : K ⟶ (fibre p s : SSet.{u})) : ∃ h, IsTransport p f a (a ≫ F) h := by
  obtain ⟨h, ⟨hh, hc⟩, h₀, h₁⟩ := hF
  refine ⟨a ▷ Δ[1] ≫ h, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hh, whiskerRight_snd_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc _
  · rw [ι₀_comp_assoc, h₀]
  · rw [ι₁_comp_assoc, h₁, Category.assoc]

variable [hq : IsSymmetricMonoidal q]

/-- Tensor products with all factors but one constant keep colimits. -/
theorem preservesColimitsOfShape_of_isPointwiseTensorOf
    (hK : IsCompatibleWithColimitsOfShape K (𝟙 _) q) {i : Fin n}
    {v : Fin n → (underlying q : SSet.{u}) _⦋0⦌}
    {a : Fin n → ((underlying q : SSet.{u}) ⟶ (underlying q : SSet.{u}))} (hi : a i = 𝟙 _)
    (hj : ∀ j ≠ i, a j = SSet.const (v j)) {x : (underlying q : SSet.{u}) ⟶ E}
    {r : Fin n → ((underlying q : SSet.{u}) ⊗ Δ[1] ⟶ E)}
    {b : (underlying q : SSet.{u}) ⟶ (underlying q : SSet.{u})}
    {t : (underlying q : SSet.{u}) ⊗ Δ[1] ⟶ E} (h : IsPointwiseTensorOf q a x r b t) :
    PreservesColimitsOfShape K b := by
  have hc := hq.isCoCartesianFibration
  have : Quasicategory (underlying q : SSet.{u}) := have := hc.1; quasicategory_fibre _ _
  obtain ⟨F, hF, -⟩ := hq.segal n
  obtain ⟨T, hT⟩ := hc.exists_isAssociatedFunctor (NFin.fold.{u} n)
  obtain ⟨y, rfl, hy⟩ := exists_isTransport_of_isTupleOf h.1
  have hyF : ∀ j, AreNaturallyEquivalent (y ≫ F j) (a j) := fun j =>
    (exists_isTransport_comp (hF j) y).choose_spec.areNaturallyEquivalent hc (hy j)
  have hyT : AreNaturallyEquivalent (y ≫ T) b :=
    (exists_isTransport_comp hT y).choose_spec.areNaturallyEquivalent hc
      (h' := t) ⟨h.2.2, h.2.1.ι₀_eq, h.2.1.ι₁_eq⟩
  have hG := ((isCompatibleWithColimitsOfShape_id_iff K q).1 hK).2 n i (fun j => v j.1) (y ≫ T)
    ⟨F, T, y, hF, hT, rfl, hi ▸ hyF i, fun j => hj j.1 j.2 ▸ hyF j.1⟩
  exact fun k z hk => (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hyT hk.1).1 (hG k z hk)

/-- The legs of a cocone in a product are invertible when those of its members are. -/
theorem hasInvertibleLegs_pi_lift {ι : Type*} {Z : ι → SSet.{u}} [HasProduct Z]
    [Quasicategory (∏ᶜ Z)] {a : ∀ i, K ⊗ Δ[1] ⟶ Z i} (h : ∀ i, HasInvertibleLegs (a i)) :
    HasInvertibleLegs (Pi.lift a) := fun l => by
  refine (isInvertibleEdge_pi _ fun i => ?_).nonempty_invStruct
  obtain ⟨I⟩ := h i l
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_ ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
  rw [Category.assoc, Pi.lift_π]
  rfl

/-- **The tensor product of a colimit cocone and of cocones with invertible legs is a colimit
cocone.** -/
theorem isColimitCocone_of_isPointwiseTensorOf
    (hK : IsCompatibleWithColimitsOfShape K (𝟙 _) q) {a : Fin n → (L ⟶ (underlying q : SSet.{u}))}
    {x : L ⟶ E} {r : Fin n → (L ⊗ Δ[1] ⟶ E)} {b : L ⟶ (underlying q : SSet.{u})}
    {t : L ⊗ Δ[1] ⟶ E} (h : IsPointwiseTensorOf q a x r b t) {D : K ⊗ Δ[1] ⟶ L} {d : L _⦋0⦌}
    (i : Fin n) (hD : ι₁ ≫ D = SSet.const d)
    (hi : IsColimitCocone (D ≫ a i) ((a i).app _ d))
    (hj : ∀ j ≠ i, HasInvertibleLegs (D ≫ a j)) : IsColimitCocone (D ≫ b) (b.app _ d) := by
  classical
  have hc := hq.isCoCartesianFibration
  have : Quasicategory (underlying q : SSet.{u}) := have := hc.1; quasicategory_fibre _ _
  let M : SSet.{u} := ∏ᶜ fun _ : Fin n => (underlying q : SSet.{u})
  have : Quasicategory M := (hq.segal n).choose_spec.2.2.1
  obtain ⟨x', r', μ, t', hμ⟩ := exists_isPointwiseTensorOf q
    (Pi.π fun _ : Fin n => (underlying q : SSet.{u}))
  have hb : AreNaturallyEquivalent (Pi.lift a ≫ μ) b :=
    (hμ.comp_left (Pi.lift a)).areNaturallyEquivalent h fun j => by
      rw [Pi.lift_π]
      exact areNaturallyEquivalent_refl _
  refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hb hD).1 ?_
  let c : K ⊗ Δ[1] ⟶ M := Pi.lift fun j =>
    if j = i then SSet.const ((a i).app _ d) else D ≫ a j
  let ins : M ⊗ (underlying q : SSet.{u}) ⟶ M := Pi.lift fun j =>
    if j = i then snd _ _ else fst _ _ ≫ Pi.π _ j
  have hc : HasInvertibleLegs c := hasInvertibleLegs_pi_lift fun j => by
    by_cases hji : j = i
    · rw [if_pos hji]
      exact HasInvertibleLegs.const _
    · rw [if_neg hji]
      exact hj j hji
  have hlift : D ≫ Pi.lift a = lift c (D ≫ a i) ≫ ins := Pi.hom_ext _ _ fun j => by
    rw [Category.assoc, Category.assoc, Pi.lift_π, Pi.lift_π]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, lift_snd]
    · rw [if_neg hji, lift_fst_assoc, Pi.lift_π, if_neg hji]
  let y : M _⦋0⦌ := (Pi.lift a).app _ d
  have e : ∀ j, (Pi.π (fun _ : Fin n => (underlying q : SSet.{u})) j).app _ y = (a j).app _ d :=
    fun j => by rw [← NatTrans.comp_app_apply, Pi.lift_π]
  have hy : ι₁ ≫ c = SSet.const y := Pi.hom_ext _ _ fun j => by
    rw [Category.assoc, Pi.lift_π, SSet.const_comp, e]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, SSet.comp_const]
    · rw [if_neg hji, ← Category.assoc, hD, SSet.const_comp]
  let w : (underlying q : SSet.{u}) ⟶ M := lift (SSet.const y) (𝟙 _) ≫ ins
  have hw : ∀ j, w ≫ Pi.π _ j = if j = i then 𝟙 _ else SSet.const ((a j).app _ d) := fun j => by
    rw [Category.assoc, Pi.lift_π]
    by_cases hji : j = i
    · rw [if_pos hji, if_pos hji, lift_snd]
    · rw [if_neg hji, if_neg hji, lift_fst_assoc, SSet.const_comp, e]
  have hz : w.app _ ((a i).app _ d) = y := pi_obj_ext _ _ _ fun j => by
    rw [← NatTrans.comp_app_apply, hw, e]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl]
      rfl
    · rw [if_neg hji]
      exact InfinityCat.const_app_zero _ _
  have hins : ins.app _ ((y, (a i).app _ d) : (M ⊗ (underlying q : SSet.{u}) : SSet.{u}) _⦋0⦌) =
      y := by
    refine Eq.trans ?_ hz
    refine congrArg (ins.app _) (Prod.ext ?_ rfl)
    exact (InfinityCat.const_app_zero y ((a i).app _ d)).symm
  have hend : (ins ≫ μ).app _ ((y, (a i).app _ d) :
      (M ⊗ (underlying q : SSet.{u}) : SSet.{u}) _⦋0⦌) = (Pi.lift a ≫ μ).app _ d :=
    congrArg (μ.app _) hins
  refine (congrArg₂ InfinityCat.IsColimitCocone ?_ hend).mp
    (hc.isColimitCocone_lift hy hi.1 (ins ≫ μ) ((congrArg₂ InfinityCat.IsColimitCocone ?_ ?_).mp
      (preservesColimitsOfShape_of_isPointwiseTensorOf hK (i := i) (v := fun j => (a j).app _ d)
        ((hw i).trans (if_pos rfl)) (fun j hji => (hw j).trans (if_neg hji)) (hμ.comp_left w)
          _ _ hi)))
  · rw [← Category.assoc, ← hlift, Category.assoc]
  · rw [Category.assoc]
    rfl
  · exact (congrArg (μ.app _) hz).trans hend.symm

/-- Tensor products keep colimits in each of two factors. -/
theorem preservesColimitsOfShape_of_isTensorProduct {C : SymmetricMonoidalInfinityCategory.{u}}
    (hK : IsCompatibleWithColimitsOfShape K (𝟙 _) C.proj)
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)
    (y : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    PreservesColimitsOfShape K (lift (𝟙 _) (SSet.const y) ≫ T) ∧
      PreservesColimitsOfShape K (lift (SSet.const y) (𝟙 _) ≫ T) := by
  have := C.isSymmetricMonoidal
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory (underlying C.proj : SSet.{u}) := have := hc.1; quasicategory_fibre _ _
  obtain ⟨F, G, hF, hG, hFG⟩ := hT
  have key : ∀ (i : Fin 2) (a : Fin 2 → ((underlying C.proj : SSet.{u}) ⟶ underlying C.proj)),
      a i = 𝟙 _ → (∀ j ≠ i, a j = SSet.const y) →
        PreservesColimitsOfShape K (lift (a 0) (a 1) ≫ T) := by
    intro i a hi hj
    obtain ⟨x, r, b, t, h⟩ := exists_isPointwiseTensorOf C.proj a
    obtain ⟨z, rfl, hz⟩ := exists_isTransport_of_isTupleOf h.1
    have hzG : ∀ j, AreNaturallyEquivalent (z ≫ G j) (a j) := fun j =>
      (exists_isTransport_comp (hG j) z).choose_spec.areNaturallyEquivalent hc (hz j)
    have hzF : AreNaturallyEquivalent (z ≫ F) b :=
      (exists_isTransport_comp hF z).choose_spec.areNaturallyEquivalent hc
        (h' := t) ⟨h.2.2, h.2.1.ι₀_eq, h.2.1.ι₁_eq⟩
    have hb := preservesColimitsOfShape_of_isPointwiseTensorOf hK (v := fun _ => y) hi hj h
    have hT := (Operators.areNaturallyEquivalent_lift (hzG 0) (hzG 1)).comp_right T
    rw [← comp_lift, Category.assoc] at hT
    have e := (hT.symm.trans (hFG.comp_left z).symm).trans hzF
    exact fun k w hk => (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e hk.1).2 (hb k w hk)
  exact ⟨key 0 ![𝟙 _, SSet.const y] rfl fun j hj => by fin_cases j <;> simp_all,
    key 1 ![SSet.const y, 𝟙 _] rfl fun j hj => by fin_cases j <;> simp_all⟩

/-- **The tensor product of colimit cocones over a sifted shape is a colimit cocone.** -/
theorem isColimitCocone_of_isSifted {C : SymmetricMonoidalInfinityCategory.{u}}
    (hS : InfinityCat.IsSifted K) (hK : IsCompatibleWithColimitsOfShape K (𝟙 _) C.proj)
    {a : Fin n → (L ⟶ (underlying C.proj : SSet.{u}))} {x : L ⟶ C.total}
    {r : Fin n → (L ⊗ Δ[1] ⟶ C.total)} {b : L ⟶ (underlying C.proj : SSet.{u})}
    {t : L ⊗ Δ[1] ⟶ C.total} (h : IsPointwiseTensorOf C.proj a x r b t) {D : K ⊗ Δ[1] ⟶ L}
    {d : L _⦋0⦌} (hD : ι₁ ≫ D = SSet.const d)
    (hi : ∀ i, InfinityCat.IsColimitCocone (D ≫ a i) ((a i).app _ d)) :
    InfinityCat.IsColimitCocone (D ≫ b) (b.app _ d) := by
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hc.1
  have : ∀ v, Quasicategory (fibre C.proj v : SSet.{u}) := fun _ => quasicategory_fibre _ _
  obtain ⟨G, hG, hE⟩ := C.isSymmetricMonoidal.segal n
  obtain ⟨F, hF⟩ := hc.exists_isAssociatedFunctor (NFin.fold.{u} n)
  obtain ⟨z, rfl, hz⟩ := exists_isTransport_of_isTupleOf h.1
  have hzG : ∀ j, AreNaturallyEquivalent (z ≫ G j) (a j) := fun j =>
    (exists_isTransport_comp (hG j) z).choose_spec.areNaturallyEquivalent hc (hz j)
  have hzF : AreNaturallyEquivalent (z ≫ F) b :=
    (exists_isTransport_comp hF z).choose_spec.areNaturallyEquivalent hc
      (h' := t) ⟨h.2.2, h.2.1.ι₀_eq, h.2.1.ι₁_eq⟩
  refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hzF hD).1 ?_
  have hDz : ι₁ ≫ D ≫ z = SSet.const (z.app _ d) := ι₁_comp_comp_eq_const z hD
  have hz' : InfinityCat.IsColimitCocone (D ≫ z) (z.app _ d) := by
    refine (hE.isColimitCocone_comp_iff hDz).1 (IsColimitCocone.of_isLimit_fan
      (productIsProduct fun _ : Fin n => (underlying C.proj : SSet.{u}))
      (ι₁_comp_comp_eq_const _ hDz) fun j => ?_)
    refine (congrArg₂ InfinityCat.IsColimitCocone ?_ ?_).mp
      ((IsColimitCocone.comp_iff_of_areNaturallyEquivalent (hzG j) hD).2 (hi j))
    · exact (D ≫= z ≫= (Pi.lift_π G j).symm).trans (by simp only [Category.assoc]; rfl)
    · rw [← Pi.lift_π G j]
      rfl
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct C
  exact C.preservesColimitsOfShape_of_isAssociatedFunctor ⟨hS.1, (Export.isCofinal_iff_o _).1 hS.2⟩
    hT (fun y => (preservesColimitsOfShape_of_isTensorProduct hK hT y).1)
    (fun y => (preservesColimitsOfShape_of_isTensorProduct hK hT y).2) (NFin.fold n) hF _ _ hz'

end SatakeTheory
