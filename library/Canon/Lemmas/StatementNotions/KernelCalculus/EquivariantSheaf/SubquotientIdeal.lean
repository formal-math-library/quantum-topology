/-
The sections of a subquotient with values in an ideal.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.SubquotientTensor

/-!
# The sections of a subquotient with values in an ideal

The multiples of the sections by a system of ideals form the kernel of the restriction to the
closed subscheme.  For a trivialised subquotient their tensor product with a cyclic one is, open
by open, the product of the coordinates.

## Main definitions and results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient.idealPart`, `shortExact_idealPart`
* `Subquotient.smul_mem_den_tensor_idealPart`
* `Subquotient.IsTrivialisedBy.bijective_lift_idealPart`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.SectionPairing.map_comp_descTensor_left`
-/

open CategoryTheory Limits Matrix DirectSum TensorProduct

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open KernelCalculus

open CategoryTheory.Linear CategoryTheory.Linear.RightModule

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- Maps injective in every weight are injective on the sums of weights. -/
theorem injective_totMap {M N : X.Modules} (f : M ⟶ N)
    (hf : ∀ A, Function.Injective (f.hom.app A)) (U : P) : Function.Injective (totMap U f) :=
  fun x y h => DirectSum.ext_component ℂ fun d =>
    hf _ ((totMapLin_apply f x d).symm.trans
      ((congrArg (fun z : Tot N U => z d) h).trans (totMapLin_apply f y d)))

namespace SectionPairing

open _root_.AlgebraicGeometry.GradedRingDiagram.SectionPairing

open External

variable {M M' N L L' : X.Modules} (β : SectionPairing M N L) (β' : SectionPairing M' N L')

/-- **Pairings that commute with maps give maps of tensor products that commute.** -/
theorem map_comp_descTensor_left (f : M ⟶ M') (ψ : L ⟶ L')
    (h : ∀ U x y, β'.bilin U (totMap U f x) y = totMap U ψ (β.bilin U x y)) :
    (tensorWith (Map.diagonal X).bimodule).map (((externalProduct X X).map f).app N) ≫
        β'.toPairing.descTensor = β.toPairing.descTensor ≫ ψ := by
  refine β.toPairing.map_comp_descTensor β'.toPairing _ ψ fun A B z y => ?_
  change External.weightPart M N A at z
  change (Map.diagonal X).homTo A B at y
  show β'.pairValue A B ⟨pairTotMap f (𝟙 N) A.pos z.1, _⟩ y = ψ.hom.app B (β.pairValue A B z y)
  by_cases hA : A.pos ≤ (B.pos, B.pos)
  swap
  · rw [β.pairValue_of_not_le hA, β'.pairValue_of_not_le hA]
    exact (map_zero _).symm
  rw [β.pairValue_of_le hA, β'.pairValue_of_le hA]
  refine Eq.trans (congrArg (fun w : Tot L' B.pos => w B.wt) ?_) (totMapLin_apply ψ _ B.wt)
  show _ = totMap B.pos ψ (y.1 • β.mulPair B.pos (pairRes M N hA z.1))
  rw [map_smul]
  refine congrArg (y.1 • ·) ?_
  show β'.mulPair B.pos (pairRes M' N hA (pairTotMap f (𝟙 N) A.pos z.1)) = _
  generalize z.1 = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul a b =>
    rw [pairTotMap, TensorProduct.map_tmul, pairRes_tmul, pairRes_tmul, mulPair_tmul, mulPair_tmul,
      ← h, totRes_totMap]
    refine congrArg (β'.bilin B.pos _) (congrArg (totRes N hA.2) ?_).symm
    exact (LinearMap.congr_fun (totMapLin_id N _) b).symm

end SectionPairing

namespace Subquotient

open _root_.AlgebraicGeometry.GradedRingDiagram.Subquotient

variable {ι κ : Type} (S : X.Subquotient ι) (T : X.Subquotient κ) (I : ∀ U, Ideal (X.ring U))
  (hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V)

/-- The multiples of the sections by the ideals, modulo those set to zero. -/
def idealPart : X.Subquotient ι :=
  (S.exp, ⟨(fun U => S.num U ⊓ (S.restrictTo I hI).den U, S.den), fun h v =>
    ⟨fun hv => ⟨S.res_num h v hv.1, (S.restrictTo I hI).res_den h v hv.2⟩, S.res_den h v⟩⟩)

/-- The inclusion of the multiples. -/
def idealPartLin : (S.idealPart I hI).LinearHom S 0 where
  lin _ := LinearMap.id
  mem_num _ _ hv := hv.1
  mem_den _ _ _ hv := hv
  piece _ _ _ _ hv i := by rw [add_zero]; exact hv i
  natural h v _ := by
    rw [LinearMap.id_apply, LinearMap.id_apply, sub_self]
    exact zero_mem _

/-- The restriction to the closed subscheme, on sections. -/
def restrictLin : S.LinearHom (S.restrictTo I hI) 0 where
  lin _ := LinearMap.id
  mem_num _ _ hv := hv
  mem_den _ _ _ hv := Submodule.mem_sup_left hv
  piece _ _ _ _ hv i := by rw [add_zero]; exact hv i
  natural h v _ := by
    rw [LinearMap.id_apply, LinearMap.id_apply, sub_self]
    exact zero_mem _

variable {S T I hI} in
/-- A function of the ideal carries what the tensor product sets to zero into what the multiples
times the second set to zero. -/
theorem smul_mem_den_tensor_idealPart {U : P} {a : X.ring U} (ha : a ∈ I U)
    {J : ∀ U, Ideal (X.ring U)} {hJ : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ J U, X.res h x ∈ J V}
    {x : ι × κ → X.ring U}
    (hx : x ∈ (S.tensorSpan T).den U) :
    a • x ∈ ((S.idealPart I hI).tensorSpan (T.restrictTo J hJ)).den U := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  clear hx
  rw [smul_add]
  refine add_mem (Submodule.smul_mem _ _ ?_) ?_
  · induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.mem_sup_left (Submodule.subset_span hy)
    | zero => exact zero_mem _
    | add y y' _ _ h h' => exact add_mem h h'
    | smul r y _ h => exact Submodule.smul_mem _ r h
  · induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, hv, u, hu, rfl⟩ := hz
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨a • v,
        ⟨Submodule.smul_mem _ _ hv, Submodule.mem_sup_right (Submodule.smul_mem_smul ha hv)⟩,
        u, Submodule.mem_sup_left hu, funext fun p => (mul_assoc _ _ _).symm⟩)
    | zero => rw [smul_zero]; exact zero_mem _
    | add z z' _ _ h h' => rw [smul_add]; exact add_mem h h'
    | smul r z _ h => rw [smul_comm]; exact Submodule.smul_mem _ r h

theorem idealPartLin_injective (A : X.Site) :
    Function.Injective ((idealPartLin S I hI).toHom.hom.app A) :=
  (injective_iff_map_eq_zero _).2 fun y hy => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (Submodule.Quotient.mk_eq_zero _).2
      (((idealPartLin S I hI).toHom_eq_zero_iff v).1 hy)

theorem idealPartLin_comp_restrictLin :
    (idealPartLin S I hI).toHom ≫ (restrictLin S I hI).toHom = 0 := by
  ext A y
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact (Submodule.Quotient.mk_eq_zero _).2 v.2.1.2

/-- **The multiples are the kernel of the restriction.** -/
theorem shortExact_idealPart :
    (ShortComplex.mk _ _ (idealPartLin_comp_restrictLin S I hI)).ShortExact := by
  refine shortExact_of_forall _ (idealPartLin_injective S I hI) (fun A x hx => ?_) fun A z => ?_
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk ⟨v.1, ⟨v.2.1, ((restrictLin S I hI).toHom_eq_zero_iff v).1 hx⟩,
      v.2.2⟩, rfl⟩
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk ⟨v.1, v.2⟩, rfl⟩

/-- The inclusion of the multiples, times a second subquotient. -/
def idealPartTensorLin : ((S.idealPart I hI).tensorSpan T).LinearHom (S.tensorSpan T) 0 where
  lin _ := LinearMap.id
  mem_num U v hv :=
    Submodule.span_mono (fun u hu => by
      obtain ⟨a, ha, b, hb, rfl⟩ := hu
      exact ⟨a, ha.1, b, hb, rfl⟩) hv
  mem_den U v _ hv :=
    (show ((S.idealPart I hI).tensorSpan T).den U ≤ (S.tensorSpan T).den U from
      sup_le_sup le_rfl (Submodule.span_mono (fun u hu => by
        obtain ⟨a, ha, b, hb, rfl⟩ := hu
        exact ⟨a, ha.1, b, hb, rfl⟩))) hv
  piece _ _ _ _ hv i := by rw [add_zero]; exact hv i
  natural h v _ := by
    rw [LinearMap.id_apply, LinearMap.id_apply, sub_self]
    exact zero_mem _

/-- The pairings commute with the inclusion of the multiples. -/
theorem tensorPairing_idealPart (U : P) (x : Tot (S.idealPart I hI).toModule U)
    (y : Tot T.toModule U) :
    (tensorPairing S T).bilin U (totMap U (idealPartLin S I hI).toHom x) y =
      totMap U (idealPartTensorLin S T I hI).toHom
        ((tensorPairing (S.idealPart I hI) T).bilin U x y) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | of j y =>
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      show mulTot S T U (totMapLin U (idealPartLin S I hI).toHom (totOf _ U i _)) (totOf _ U j _) =
        totMapLin U (idealPartTensorLin S T I hI).toHom
          (mulTot (S.idealPart I hI) T U (totOf _ U i _) (totOf _ U j _))
      refine (congrArg (fun a => mulTot S T U a (totOf T.toModule U j (Submodule.Quotient.mk w)))
        (totMapLin_totOf (idealPartLin S I hI).toHom i _)).trans ?_
      refine ((mulTot_totOf S T U i j ⟨v.1, v.2.1.1, v.2.2⟩ w).trans ?_)
      refine Eq.trans ?_ (congrArg (totMapLin U (idealPartTensorLin S T I hI).toHom)
        (mulTot_totOf (S.idealPart I hI) T U i j v w)).symm
      exact ((totMapLin_totOf (idealPartTensorLin S T I hI).toHom (i + j)
        (Submodule.Quotient.mk (mulSection (S.idealPart I hI) T U i j v w))).trans rfl).symm

variable [Fintype ι] [Fintype κ] {S T}

/-- A trivialised subquotient is cyclic without ideal. -/
theorem IsTrivialisedBy.isCyclicBy {U : P} {g φ : ι → X.ring U} {η : ℤ}
    (h : S.IsTrivialisedBy U g φ η) : S.IsCyclicBy U g φ η ⊥ where
  mem_num := h.mem_num
  isHomogeneous := h.isHomogeneous
  isHomogeneous_form := h.isHomogeneous_form
  dot_eq_one := h.dot_eq_one
  hasComponents := HasComponents.bot U
  dot_den v hv := by rw [h.dot_den v hv]; exact zero_mem _
  smul_mem a ha := by rw [(Submodule.mem_bot _).1 ha, zero_smul]; exact zero_mem _
  sub_mem := h.sub_mem

namespace IsTrivialisedBy

variable {U : P} {g φ : ι → X.ring U} {η : ℤ} (h : S.IsTrivialisedBy U g φ η)
  {g' φ' : κ → X.ring U} {η' : ℤ} {J : Ideal (X.ring U)} (h' : T.IsCyclicBy U g' φ' η' J)

include h h'

omit h' in
/-- The form on a product of the multiples lies in the ideal. -/
theorem dot_mem_of_mem_num {u : ι × κ → X.ring U}
    (hu : u ∈ ((S.idealPart I hI).tensorSpan T).num U) :
    (fun p => φ p.1 * φ' p.2) ⬝ᵥ u ∈ I U := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, w, -, rfl⟩ := hx
    rw [IsCyclicBy.dot_mul_mul]
    exact Ideal.mul_mem_right _ _ ((h.mem_den_restrictTo_iff hv.1).1 hv.2)
  | zero => rw [dotProduct_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [dotProduct_add]; exact add_mem ha hb
  | smul r a _ ha => rw [dotProduct_smul]; exact Ideal.mul_mem_left _ r ha

/-- The form on what is set to zero lies in the product of the ideals. -/
theorem dot_mem_of_mem_den {u : ι × κ → X.ring U}
    (hu : u ∈ ((S.idealPart I hI).tensorSpan T).den U) :
    (fun p => φ p.1 * φ' p.2) ⬝ᵥ u ∈ I U * J := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
  rw [dotProduct_add]
  clear hu
  refine add_mem ?_ ?_
  · induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, w, -, rfl⟩ := hx
      rw [IsCyclicBy.dot_mul_mul, h.dot_den v hv, zero_mul]
      exact zero_mem _
    | zero => rw [dotProduct_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [dotProduct_add]; exact add_mem ha hb
    | smul r a _ ha => rw [dotProduct_smul]; exact Ideal.mul_mem_left _ r ha
  · induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, w, hw, rfl⟩ := hx
      rw [IsCyclicBy.dot_mul_mul]
      exact Ideal.mul_mem_mul ((h.mem_den_restrictTo_iff hv.1).1 hv.2) (h'.dot_den w hw)
    | zero => rw [dotProduct_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [dotProduct_add]; exact add_mem ha hb
    | smul r a _ ha => rw [dotProduct_smul]; exact Ideal.mul_mem_left _ r ha

/-- A product of the multiples is congruent to a multiple of the product of the generators. -/
theorem sub_mem_den_idealPart {u : ι × κ → X.ring U}
    (hu : u ∈ ((S.idealPart I hI).tensorSpan T).num U) :
    u - ((fun p => φ p.1 * φ' p.2) ⬝ᵥ u) • (fun p : ι × κ => g p.1 * g' p.2) ∈
      ((S.idealPart I hI).tensorSpan T).den U := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, w, hw, rfl⟩ := hx
    rw [IsCyclicBy.dot_mul_mul]
    have e : (fun p : ι × κ => v p.1 * w p.2) -
        ((φ ⬝ᵥ v) * (φ' ⬝ᵥ w)) • (fun p : ι × κ => g p.1 * g' p.2) =
      (fun p : ι × κ => (v - (φ ⬝ᵥ v) • g) p.1 * w p.2) +
        fun p : ι × κ => ((φ ⬝ᵥ v) • g) p.1 * (w - (φ' ⬝ᵥ w) • g') p.2 := funext fun p => by
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [e]
    exact add_mem
      (Submodule.mem_sup_left (Submodule.subset_span ⟨_, h.sub_mem v hv.1, w, hw, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨_, ⟨Submodule.smul_mem _ _ h.mem_num,
        Submodule.mem_sup_right (Submodule.smul_mem_smul
          ((h.mem_den_restrictTo_iff hv.1).1 hv.2) h.mem_num)⟩, _, h'.sub_mem w hw, rfl⟩))
  | zero =>
    rw [dotProduct_zero, zero_smul, sub_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [dotProduct_add, add_smul, add_sub_add_comm]
    exact add_mem ha hb
  | smul r a _ ha =>
    rw [dotProduct_smul, smul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ r ha

omit h' in
/-- The value of the form on the multiples of all weights. -/
def idealPartForm : Tot (S.idealPart I hI).toModule U →ₗ[X.ring U] X.ring U :=
  (Submodule.quotEquivOfEqBot ⊥ rfl).toLinearMap ∘ₗ h.isCyclicBy.totEquiv.toLinearMap ∘ₗ
    totMap U (idealPartLin S I hI).toHom

omit h' in
theorem idealPartForm_totOf (k : ℤ) (v : (S.idealPart I hI).weightPart (⟨U, k⟩ : X.Site)) :
    h.idealPartForm I hI (totOf _ U k (Submodule.Quotient.mk v)) = φ ⬝ᵥ v.1 := by
  refine (congrArg (fun z => Submodule.quotEquivOfEqBot ⊥ rfl (h.isCyclicBy.totEquiv z))
    (totMapLin_totOf (idealPartLin S I hI).toHom k _)).trans ?_
  exact congrArg (Submodule.quotEquivOfEqBot (⊥ : Ideal (X.ring U)) rfl)
    (h.isCyclicBy.totEquiv_totOf k ⟨v.1, v.2.1.1, v.2.2⟩)

omit h' in
theorem idealPartForm_injective : Function.Injective (h.idealPartForm I hI) :=
  (Submodule.quotEquivOfEqBot (⊥ : Ideal (X.ring U)) rfl).injective.comp
    (h.isCyclicBy.totEquiv.injective.comp
      (injective_totMap _ (idealPartLin_injective S I hI) U))

omit h' in
/-- Every element of the ideal is the value of the form on some multiples. -/
theorem exists_idealPartForm_eq (hc : HasComponents (I U)) {a : X.ring U} (ha : a ∈ I U) :
    ∃ x, h.idealPartForm I hI x = a := by
  let s := ((X.coaction U a).coeff).support
  have hv : ∀ d, ((X.coaction U a).coeff d) • g ∈
      (S.idealPart I hI).weightPart (⟨U, d + η⟩ : X.Site) := fun d =>
    ⟨⟨Submodule.smul_mem _ _ h.mem_num,
        Submodule.mem_sup_right (Submodule.smul_mem_smul (hc a ha d) h.mem_num)⟩, fun i => by
      show _ * g i ∈ X.piece U (d + η - S.exp i)
      rw [show d + η - S.exp i = d + (η - S.exp i) by ring]
      exact mul_mem_piece (LaurentCoaction.coeff_mem_piece (X.isCoaction U) a d)
        (h.isHomogeneous i)⟩
  refine ⟨∑ d ∈ s, totOf _ U (d + η) (Submodule.Quotient.mk ⟨_, hv d⟩), ?_⟩
  refine ((map_sum (h.idealPartForm I hI) _ s).trans
    (Finset.sum_congr rfl fun d _ => ?_)).trans (sum_coeff_coaction a)
  refine (h.idealPartForm_totOf I hI (d + η) ⟨_, hv d⟩).trans ?_
  show φ ⬝ᵥ (((X.coaction U a).coeff d) • g) = _
  rw [dotProduct_smul, h.dot_eq_one, smul_eq_mul, mul_one]

/-- The value of the form on products of one weight, modulo the product of the ideals. -/
def idealPartValue (k : ℤ) :
    ((S.idealPart I hI).tensorSpan T).toModule.obj.obj (⟨U, k⟩ : X.Site) →ₗ[ℂ]
      X.ring U ⧸ (I U * J) :=
  Submodule.liftQ _
    { toFun := fun v : ((S.idealPart I hI).tensorSpan T).weightPart (⟨U, k⟩ : X.Site) =>
        Ideal.Quotient.mk (I U * J) ((fun p : ι × κ => φ p.1 * φ' p.2) ⬝ᵥ v.1)
      map_add' := fun v w => by
        show Ideal.Quotient.mk _ (_ ⬝ᵥ (v.1 + w.1)) = _
        rw [dotProduct_add, map_add]
      map_smul' := fun r v => by
        show Ideal.Quotient.mk _ (_ ⬝ᵥ (r • v.1)) = r • Ideal.Quotient.mk _ (_ ⬝ᵥ v.1)
        rw [dotProduct_smul]
        rfl }
    fun v hv => Ideal.Quotient.eq_zero_iff_mem.2 (h.dot_mem_of_mem_den I hI h' hv)

/-- A product with the generator has the value of the form. -/
theorem toModule_idealPartValue_mulTot (x : Tot (S.idealPart I hI).toModule U) :
    DirectSum.toModule ℂ ℤ _ (h.idealPartValue I hI h')
        (mulTot (S.idealPart I hI) T U x
          (totOf T.toModule U η' (Submodule.Quotient.mk h'.genSection))) =
      Ideal.Quotient.mk (I U * J) (h.idealPartForm I hI x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | of k x =>
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (congrArg (DirectSum.toModule ℂ ℤ _ (h.idealPartValue I hI h'))
      (mulTot_totOf (S.idealPart I hI) T U k η' v h'.genSection)).trans ?_
    refine ((DirectSum.toModule_lof _ _ _).trans ?_).trans
      (congrArg (Ideal.Quotient.mk _) (h.idealPartForm_totOf I hI k v).symm)
    show Ideal.Quotient.mk (I U * J)
      ((fun p : ι × κ => φ p.1 * φ' p.2) ⬝ᵥ fun p : ι × κ => v.1 p.1 * g' p.2) = _
    rw [IsCyclicBy.dot_mul_mul, h'.dot_eq_one, mul_one]

/-- The products with the generator fill the sums of weights. -/
theorem exists_mulTot_eq (k : ℤ)
    (u : ((S.idealPart I hI).tensorSpan T).weightPart (⟨U, k⟩ : X.Site)) :
    ∃ x, mulTot (S.idealPart I hI) T U x
        (totOf T.toModule U η' (Submodule.Quotient.mk h'.genSection)) =
      totOf _ U k (Submodule.Quotient.mk u) := by
  have ha := h.dot_mem_of_mem_num (φ' := φ') I hI u.2.1
  have hk : (fun p : ι × κ => φ p.1 * φ' p.2) ⬝ᵥ u.1 ∈ X.piece U (k - (η + η')) :=
    (h.isCyclicBy.tensor h').dot_mem_piece u.2.2
  let v : (S.idealPart I hI).weightPart (⟨U, k - η'⟩ : X.Site) :=
    ⟨((fun p : ι × κ => φ p.1 * φ' p.2) ⬝ᵥ u.1) • g, ⟨Submodule.smul_mem _ _ h.mem_num,
      Submodule.mem_sup_right (Submodule.smul_mem_smul ha h.mem_num)⟩, fun i => by
      show _ * g i ∈ X.piece U (k - η' - S.exp i)
      rw [show k - η' - S.exp i = (k - (η + η')) + (η - S.exp i) by ring]
      exact mul_mem_piece hk (h.isHomogeneous i)⟩
  have hw : (fun p : ι × κ => v.1 p.1 * g' p.2) ∈
      ((S.idealPart I hI).tensorSpan T).weightPart (⟨U, k⟩ : X.Site) :=
    (congrArg (fun l => (fun p : ι × κ => v.1 p.1 * g' p.2) ∈
      ((S.idealPart I hI).tensorSpan T).weightPart (⟨U, l⟩ : X.Site)) (sub_add_cancel k η')).mp
      (mul_mem_weightPart (S.idealPart I hI) T v h'.genSection)
  refine ⟨totOf _ U (k - η') (Submodule.Quotient.mk v), ?_⟩
  refine (mulTot_totOf (S.idealPart I hI) T U (k - η') η' v h'.genSection).trans ?_
  refine (totOf_mk_eq (sub_add_cancel k η') _ ⟨_, hw⟩ rfl).trans (congrArg (totOf _ U k) ?_)
  refine (Submodule.Quotient.eq _).2 ?_
  show (fun p : ι × κ => v.1 p.1 * g' p.2) - u.1 ∈ ((S.idealPart I hI).tensorSpan T).den U
  refine (Submodule.neg_mem_iff _).1 ?_
  rw [neg_sub]
  refine (congrArg (fun w => u.1 - w ∈ ((S.idealPart I hI).tensorSpan T).den U)
    (funext fun p => ?_)).mp (h.sub_mem_den_idealPart I hI h' u.2.1)
  exact (mul_assoc _ _ _).symm

/-- **The multiples times a cyclic subquotient**: their pairing is the tensor product. -/
theorem bijective_lift_idealPart (hc : HasComponents (I U)) :
    Function.Bijective
      (TensorProduct.lift ((tensorPairing (S.idealPart I hI) T).bilin U)) := by
  let y₀ := totOf T.toModule U η' (Submodule.Quotient.mk h'.genSection)
  have hy₀ : h'.totEquiv.symm 1 = y₀ := h'.totEquiv_symm_one
  have hgen : ∀ z : Tot (S.idealPart I hI).toModule U ⊗[X.ring U] Tot T.toModule U,
      ∃ x, z = x ⊗ₜ y₀ := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
    | add z z' hz hz' =>
      obtain ⟨x, rfl⟩ := hz
      obtain ⟨x', rfl⟩ := hz'
      exact ⟨x + x', (TensorProduct.add_tmul _ _ _).symm⟩
    | tmul a b =>
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (h'.totEquiv b)
      refine ⟨r • a, ?_⟩
      rw [TensorProduct.smul_tmul, ← hy₀]
      exact congrArg (a ⊗ₜ ·) ((h'.totEquiv.symm_apply_apply b).symm.trans
        ((congrArg _ hr.symm).trans (h'.totEquiv_symm_mk r)))
  have hy : ∀ b ∈ J, b • y₀ = 0 := fun b hb => by
    rw [← hy₀, ← h'.totEquiv_symm_mk, Ideal.Quotient.eq_zero_iff_mem.2 hb, map_zero]
  have hker : ∀ a ∈ I U * J, ∀ x, h.idealPartForm I hI x = a → x ⊗ₜ[X.ring U] y₀ = 0 := by
    intro a ha
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      intro x hx
      obtain ⟨x₁, hx₁⟩ := h.exists_idealPartForm_eq I hI hc ha
      obtain rfl : x = b • x₁ := h.idealPartForm_injective I hI
        (hx.trans (by rw [map_smul, hx₁, smul_eq_mul, mul_comm]))
      rw [TensorProduct.smul_tmul, hy b hb, TensorProduct.tmul_zero]
    | add a ha b hb iha ihb =>
      intro x hx
      obtain ⟨x₁, hx₁⟩ :=
        h.exists_idealPartForm_eq I hI hc (Ideal.mul_le_inf (I := I U) (J := J) ha).1
      rw [← add_sub_cancel x₁ x, TensorProduct.add_tmul, iha x₁ hx₁,
        ihb _ (by rw [map_sub, hx, hx₁, add_sub_cancel_left]), add_zero]
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun w => ?_⟩
  · obtain ⟨x, rfl⟩ := hgen z
    have hz' : mulTot (S.idealPart I hI) T U x y₀ = 0 := hz
    have hv := h.toModule_idealPartValue_mulTot I hI h' x
    rw [hz', map_zero] at hv
    exact hker _ (Ideal.Quotient.eq_zero_iff_mem.1 hv.symm) x rfl
  · induction w using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨z, hz⟩ := ha
      obtain ⟨z', hz'⟩ := hb
      exact ⟨z + z', by rw [map_add, hz, hz']⟩
    | of k w =>
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      obtain ⟨x, hx⟩ := h.exists_mulTot_eq I hI h' k u
      exact ⟨x ⊗ₜ y₀, hx⟩

end IsTrivialisedBy

end Subquotient

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
