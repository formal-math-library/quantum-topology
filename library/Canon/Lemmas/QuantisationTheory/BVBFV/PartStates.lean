/-
The states of a part of a closed manifold.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.PieceForm
import Canon.Lemmas.QuantisationTheory.BVBFV.MappedFields
import Canon.Lemmas.QuantisationTheory.BVBFV.PartForms
import Canon.Lemmas.FieldTheoryResults.BVBFV.RestrictionParts

/-!
# The states of a part of a closed manifold

Let `j` be a smooth injective map of closed oriented manifolds of one dimension which preserves the
orientations, so that it makes the first a union of components of the second.  Restriction of
fields identifies the states of the first with the states of the second that see only the fields on
the image.

## Main results

* `QuantisationTheory.BVBFV.bijOn_comap_restrictionMap`: **the states on a part are the states of
  that part**, a closed manifold of its own.

This file contains lemmas and auxiliary definitions only.
-/

open Function Set
open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

namespace PartInclusion

variable {n k : ℕ} {N₁ N : Type} [TopologicalSpace N₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁] [IsManifold (𝓡 n) ∞ N₁] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {j : N₁ → N}
  {ι : Type} {a₁ : Set N₁} {aPart : Set N}

/-- A term with another form, on another manifold. -/
def withKernel (t : CornerTerm n N k)
    (κ : (Fin t.points → N₁) → PowerVector n t.points [⋀^Fin t.degree]→L[ℝ] ℝ) :
    CornerTerm n N₁ k where
  weight := t.weight
  points := t.points
  place := t.place
  surjective_place := t.surjective_place
  degree := t.degree
  kernel := κ

variable [T2Space N₁] [CompactSpace N₁] [T2Space N] [CompactSpace N]
  {oN₁ : Manifold.Orientation (𝓡 n) N₁} {oN : Manifold.Orientation (𝓡 n) N}
  (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j) (hinj : Injective j) (ho : oN₁.Preserves oN j)

include hj hinj ho in
/-- **The integral of a term over configurations in a part**, if its integrand lives there. -/
theorem integral_withKernel {t : CornerTerm n N k}
    {κ : (Fin t.points → N₁) → PowerVector n t.points [⋀^Fin t.degree]→L[ℝ] ℝ}
    (hκ : ∀ x, κ x = (t.kernel (j ∘ x)).compContinuousLinearMap (powerDeriv j x))
    {c : Fin k → FieldKind ι} {β : ∀ i, KindForms n N aPart (c i)}
    {α : ∀ i, KindForms n N₁ a₁ (c i)}
    (hα : ∀ i, (α i).1 = Manifold.pullback (𝓡 n) (𝓡 n) j (β i).1)
    (hsupp : ∀ x y w, t.integrand c β x y w ≠ 0 → ∀ v, y v ∈ range j) :
    (IsConfigurationIntegrable (emptyOrientation n) oN₁ ((withKernel t κ).integrand c α) ↔
        IsConfigurationIntegrable (emptyOrientation n) oN (t.integrand c β)) ∧
      configurationIntegral (emptyOrientation n) oN (t.integrand c β) =
        configurationIntegral (emptyOrientation n) oN₁ ((withKernel t κ).integrand c α) := by
  have hpull : piecePullback id j (t.integrand c β) = (withKernel t κ).integrand c α := by
    funext x y w
    refine congrArg Complex.ofReal ?_
    show wedgeValue _ (⇑(powerDeriv j y) ∘ fun r => (w r).2) = _
    rw [← wedgeValue_map_comp, List.map_cons, List.map_ofFn]
    refine congrArg (fun l => wedgeValue l _) (congrArg₂ List.cons
      (congrArg (Sigma.mk t.degree) (hκ y).symm) (congrArg List.ofFn (funext fun i =>
        congrArg (Sigma.mk (c i).2.2) (ContinuousAlternatingMap.ext fun v => ?_))))
    exact (DFunLike.congr_fun (congrFun (hα i) (y (t.place i))) fun r => v r (t.place i)).symm
  have h := configurationIntegral_piecePullback (oA := emptyOrientation n)
    (isPointMap_id (emptyOrientation n) isOpen_univ)
    (isPointMap_of_preservesAt isOpen_univ hj hinj.injOn fun x _ => ho x)
    (Supplements.isTopForm_wedgeValue_snd _) (F := t.integrand c β)
    (fun x y w hne => ⟨fun v => v.elim0, fun v => image_univ.symm.subset (hsupp x y w hne v)⟩)
    fun _ _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩
  rw [hpull] at h
  refine ⟨h.1, ?_⟩
  by_cases hi : IsConfigurationIntegrable (emptyOrientation n) oN (t.integrand c β)
  · exact h.2 hi
  · exact (if_neg hi).trans (if_neg fun hi' => hi (h.1.1 hi')).symm

include hj hinj ho in
/-- **A form on configurations in the part extends by zero** to configurations in the whole. -/
theorem exists_extendedForm {m D : ℕ} {κ : (Fin m → N₁) → PowerVector n m [⋀^Fin D]→L[ℝ] ℝ}
    (hκ : IsLogForm κ) : ∃ γ : (Fin m → N) → PowerVector n m [⋀^Fin D]→L[ℝ] ℝ,
      IsLogForm γ ∧ (∀ y, γ y ≠ 0 → ∀ v, y v ∈ range j) ∧
        ∀ x, (γ (j ∘ x)).compContinuousLinearMap (powerDeriv j x) = κ x := by
  have hd := fun x => (frameSign_mfderiv_of_preservesAt (ho x)).1
  rcases isEmpty_or_nonempty N₁ with h | h
  · rcases m with _ | m
    · refine ⟨fun _ => κ Fin.elim0, GluedRegular.isLogForm_noPoints κ, fun y _ v => v.elim0,
        fun x => ContinuousAlternatingMap.ext fun v => ?_⟩
      rw [Subsingleton.elim x Fin.elim0]
      exact congrArg (κ Fin.elim0) (funext fun _ => Subsingleton.elim (α := PowerVector n 0) _ _)
    · exact ⟨0, isLogForm_zero, fun y hy => absurd rfl hy, fun x => h.elim (x 0)⟩
  obtain ⟨r, hr, hrj⟩ := exists_leftInverse hj hinj hd
  have hrd : ∀ x u, mfderiv (𝓡 n) (𝓡 n) r (j x) (mfderiv (𝓡 n) (𝓡 n) j x u) = u := fun x u => by
    have h2 := mfderiv_comp x (hr.mdifferentiableAt (x := j x) (by simp))
      (hj.mdifferentiableAt (x := x) (by simp))
    rw [show r ∘ j = id from funext hrj, mfderiv_id] at h2
    exact (DFunLike.congr_fun h2 u).symm
  refine ⟨GluedRegular.clopenPullback r (range j) κ, GluedRegular.isLogForm_clopenPullback
    (isClopen_range hj hd) hr ?_ ?_ hκ, fun y hy => by_contra fun hn => hy (if_neg hn),
    fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ h
    rw [← hrj x, h, hrj]
  · rintro _ ⟨x, rfl⟩
    refine ⟨fun u u' h => ?_, fun u => ⟨_, hrd x u⟩⟩
    obtain ⟨v, rfl⟩ := (hd x).2 u
    obtain ⟨v', rfl⟩ := (hd x).2 u'
    rw [hrd, hrd] at h
    rw [h]
  · rw [GluedRegular.clopenPullback, if_pos (show ∀ v, (j ∘ x) v ∈ range j from
      fun v => mem_range_self (x v))]
    refine ContinuousAlternatingMap.ext fun w => ?_
    show κ (r ∘ j ∘ x) (fun a v => mfderiv (𝓡 n) (𝓡 n) r (j (x v))
      (mfderiv (𝓡 n) (𝓡 n) j (x v) (w a v))) = κ x w
    refine (congrArg (κ (r ∘ j ∘ x)) (funext fun a => funext fun v => hrd (x v) (w a v))).trans ?_
    rw [show r ∘ j ∘ x = x from funext fun v => hrj (x v)]

omit [IsManifold (𝓡 n) ∞ N₁] [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁]
  [T2Space N₁] [CompactSpace N₁] in
/-- A sum of regular functions of fields over a list is regular. -/
theorem isLogSum_listSum {A : Type} {c : Fin k → WordKind ι} {Φ : A → FieldFunction n N aPart c}
    {l : List A} (h : ∀ t ∈ l, IsLogSum oN c (Φ t)) :
    IsLogSum oN c fun q β => (l.map fun t => Φ t q β).sum := by
  induction l with
  | nil => exact isLogSum_zero oN c
  | cons t l ih =>
    exact (h t List.mem_cons_self).add (ih fun u hu => h u (List.mem_cons_of_mem t hu))

variable (ha : a₁ = j ⁻¹' aPart) {c : Fin k → WordKind ι}

include hinj ho in
/-- **A regular functional of the fields on the part**, as one of the fields on the whole. -/
theorem isLogSum_restriction {Φ : FieldFunction n N₁ a₁ c} (h : IsLogSum oN₁ c Φ) :
    IsLogSum oN c fun q β => Φ q fun i =>
      sidePullback j hj (preimage_side ha (c i).1) (q i) (β i) := by
  obtain ⟨ts, hts, hv⟩ := h
  simp only [hv]
  refine isLogSum_listSum fun t ht => ?_
  obtain ⟨h1, h2, h3⟩ := hts t ht
  obtain ⟨γ, hγ, hsupp, hκ⟩ := exists_extendedForm hj hinj ho (isLogForm_kernel h1 h2)
  have key := fun (q : Fin k → ℕ) (β : ∀ i, KindForms n N aPart ((c i).inDegree (q i))) =>
    integral_withKernel hj hinj ho (t := withKernel t γ) (κ := t.kernel) (fun x => (hκ x).symm)
      (β := β) (α := fun i => sidePullback j hj (preimage_side ha (c i).1) (q i) (β i))
      (fun i => rfl) fun x y w hne => hsupp y fun h0 => hne (congrArg Complex.ofReal
        (wedgeValue_eq_zero_of_mem (List.mem_cons.2 (Or.inl (congrArg (Sigma.mk _) h0.symm))) _))
  refine ⟨[withKernel t γ], fun u hu => ?_, fun q β => ?_⟩
  · obtain rfl := List.mem_singleton.1 hu
    exact ⟨hγ.1, hγ.2, fun q β => (key q β).1.1 (h3 q _)⟩
  · rw [List.map_singleton, List.sum_singleton]
    exact congrArg (_ * ·) (key q β).2.symm

include hinj ho in
/-- **A regular functional of the fields on the whole**, on fields extended by zero. -/
theorem isLogSum_extension {E : ∀ (b : Bool) (q : ℕ),
      sideForms n N₁ (bif b then a₁ else a₁ᶜ) q →ₗ[ℝ]
        sideForms n N (bif b then aPart else aPartᶜ) q}
    (hE : ∀ b q α, sidePullback j hj (preimage_side ha b) q (E b q α) = α ∧
      ∀ y ∉ range j, (E b q α).1 y = 0)
    {Φ : FieldFunction n N aPart c} (h : IsLogSum oN c Φ) :
    IsLogSum oN₁ c fun q α => Φ q fun i => E (c i).1 (q i) (α i) := by
  have hd := fun x => (frameSign_mfderiv_of_preservesAt (ho x)).1
  obtain ⟨ts, hts, hv⟩ := h
  simp only [hv]
  refine isLogSum_listSum fun t ht => ?_
  obtain ⟨h1, h2, h3⟩ := hts t ht
  have hα : ∀ (q : Fin k → ℕ) (α : ∀ i, KindForms n N₁ a₁ ((c i).inDegree (q i))) i,
      (α i).1 = Manifold.pullback (𝓡 n) (𝓡 n) j (E (c i).1 (q i) (α i)).1 := fun q α i =>
    congrArg Subtype.val (hE (c i).1 (q i) (α i)).1.symm
  have key := fun (q : Fin k → ℕ) (α : ∀ i, KindForms n N₁ a₁ ((c i).inDegree (q i))) =>
    integral_withKernel hj hinj ho (t := t) (κ := GluedRegular.clopenPullback j univ t.kernel)
      (c := fun i => (c i).inDegree (q i)) (β := fun i => E (c i).1 (q i) (α i)) (α := α)
      (fun x => if_pos fun v => mem_univ (x v)) (hα q α) fun x y w hne v => by_contra fun hv => by
        obtain ⟨i, rfl⟩ := t.surjective_place v
        refine hne (congrArg Complex.ofReal (wedgeValue_eq_zero_of_mem (q := q i)
          (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, congrArg (Sigma.mk (q i)) ?_⟩)) _))
        rw [show (E (c i).1 (q i) (α i)).1 (y (t.place i)) = 0 from (hE _ _ (α i)).2 _ hv]
        rfl
  have hκ := GluedRegular.isLogForm_clopenPullback isClopen_univ hj hinj.injOn (fun x _ => hd x)
    (isLogForm_kernel h1 h2)
  refine ⟨[withKernel t (GluedRegular.clopenPullback j univ t.kernel)], fun u hu => ?_,
    fun q α => ?_⟩
  · obtain rfl := List.mem_singleton.1 hu
    exact ⟨hκ.1, hκ.2, fun q α => (key q α).1.2 (h3 q _)⟩
  · rw [List.map_singleton, List.sum_singleton]
    exact congrArg (_ * ·) (key q α).2

variable {E : ∀ (b : Bool) (q : ℕ), sideForms n N₁ (bif b then a₁ else a₁ᶜ) q →ₗ[ℝ]
    sideForms n N (bif b then aPart else aPartᶜ) q}
  (hE : ∀ b q α, sidePullback j hj (preimage_side ha b) q (E b q α) = α ∧
    ∀ y ∉ range j, (E b q α).1 y = 0)

omit [T2Space N₁] [CompactSpace N] in
include ho hE in
/-- Extension by zero commutes with the differential. -/
theorem signedDerivative_extension (hA : IsClopen aPart) (b : Bool) (r : ℤ) (q : ℕ)
    (α : sideForms n N₁ (bif b then a₁ else a₁ᶜ) q) :
    signedDerivative (bif b then aPart else aPartᶜ) r q (E b q α) =
      E b (q + 1) (signedDerivative (bif b then a₁ else a₁ᶜ) r q α) := by
  have hd := fun x => (frameSign_mfderiv_of_preservesAt (ho x)).1
  have hs : IsClosed (bif b then aPart else aPartᶜ) := by
    cases b
    exacts [hA.compl.isClosed, hA.isClosed]
  refine Subtype.ext (funext fun y => ?_)
  by_cases hy : y ∈ range j
  · refine eq_of_sidePullback_eq hj hd (preimage_side ha b) ?_ hy
    rw [← signedDerivative_sidePullback hj (preimage_side ha b) hs, (hE b q α).1,
      (hE b (q + 1) _).1]
  · rw [(hE b (q + 1) _).2 y hy]
    refine Union.signedDerivative_eq_zero_nhds r _ q _ ?_
    filter_upwards [(isClopen_range hj hd).compl.isOpen.mem_nhds hy] with z hz
    exact (hE b q α).2 z hz

omit [T2Space N₁] [CompactSpace N₁] [T2Space N] [CompactSpace N] in
/-- Without residual coordinates the restriction pulls back the forms of the fields. -/
theorem restrictionParts_eq_mapFields :
    restrictionParts (ι := ι) (deg := Empty.elim) (deg₁ := Empty.elim) j hj ha (fun r => r.elim)
        (fun r => r.elim) =
      mapFields fun b q => sidePullback j hj (preimage_side ha b) q := by
  unfold restrictionParts mapFields
  congr 1
  funext i
  rcases i with ⟨_, _, r⟩ | ⟨b, I, q⟩
  · exact r.elim
  · rfl

end PartInclusion

open PartInclusion

variable {n : ℕ} {N₁ N : Type} [TopologicalSpace N₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁] [IsManifold (𝓡 n) ∞ N₁] [T2Space N₁]
  [CompactSpace N₁] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {j : N₁ → N} {ι : Type} {a₁ : Set N₁}
  {aPart : Set N} {oN₁ : Manifold.Orientation (𝓡 n) N₁} {oN : Manifold.Orientation (𝓡 n) N}

/-- **The states on a part are the states of that part**, a closed manifold of its own: restriction
of fields along its inclusion `j` is a bijection. -/
theorem bijOn_comap_restrictionMap (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j) (hinj : Injective j)
    (ho : oN₁.Preserves oN j) (ha : a₁ = j ⁻¹' aPart) (hA : IsClopen aPart) :
    BijOn (restrictionMap j hj ha (fun r => r.elim) fun r => r.elim).comap
      (stateSpace ι a₁ Empty Empty.elim oN₁ :
        Set (List (boundarySpace n N₁ ι a₁).Point → LaurentSeries ℂ))
      (supportedStates ι Empty aPart Empty.elim oN (range j) :
        Set (List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ)) := by
  have hd := fun x => (frameSign_mfderiv_of_preservesAt (ho x)).1
  have hA₁ : IsClopen a₁ := ha ▸ hA.preimage hj.continuous
  have hs : ∀ b : Bool, IsClosed (bif b then aPart else aPartᶜ) := fun b => by
    cases b
    exacts [hA.compl.isClosed, hA.isClosed]
  choose E hE using fun (b : Bool) (q : ℕ) => exists_extension hj hinj hd (preimage_side ha b) q
  set P : ∀ (b : Bool) (q : ℕ), sideForms n N (bif b then aPart else aPartᶜ) q →ₗ[ℝ]
    sideForms n N₁ (bif b then a₁ else a₁ᶜ) q := fun b q => sidePullback j hj (preimage_side ha b) q
  have hPE : ∀ x : (boundarySpace n N₁ ι a₁).Point, mapField P (mapField E x) = x := by
    rintro ⟨⟨_, _, r⟩ | ⟨b, I, q⟩, α⟩
    · exact r.elim
    · exact congrArg (Sigma.mk (Sum.inr (b, I, q))) (hE b q α).1
  let s : TopologicalSpace.Clopens N := ⟨range j, isClopen_range hj hd⟩
  have hEP : ∀ x : (boundarySpace n N ι aPart).Point, mapField E (mapField P x) =
      Union.fieldPart s x := by
    rintro ⟨⟨_, _, r⟩ | ⟨b, I, q⟩, α⟩
    · exact r.elim
    · refine congrArg (Sigma.mk (Sum.inr (b, I, q))) (Subtype.ext (funext fun y => ?_))
      by_cases hy : y ∈ range j
      · exact (eq_of_sidePullback_eq hj hd (preimage_side ha b) (hE b q _).1 hy).trans
          (Union.formPart_apply_of_mem s _ _ α hy).symm
      · exact ((hE b q _).2 y hy).trans (Union.formPart_apply_of_notMem s _ _ α hy).symm
  have hmap : ∀ f ∈ stateSpace ι a₁ Empty Empty.elim oN₁,
      (restrictionMap j hj ha (fun r => r.elim) fun r => r.elim).comap f =
        comap (mapFields P) f := fun f hf => by
    rw [comap_restrictionMap _ _ _ _ _ hf.1, restrictionParts_eq_mapFields]
  have hback : ∀ f : List (boundarySpace n N₁ ι a₁).Point → LaurentSeries ℂ,
      comap (mapFields E) (comap (mapFields P) f) = f := fun f => funext fun l => by
    rw [comap_mapFields, comap_mapFields, List.map_map,
      List.map_congr_left (f := mapField P ∘ mapField E) (g := id) fun x _ => hPE x, List.map_id]
  refine ⟨fun f hf => ?_, fun f hf f' hf' h => ?_, fun g hg => ?_⟩
  · rw [hmap f hf]
    refine ⟨comap_mapFields_mem_stateSpace P (fun b r q α =>
      signedDerivative_sidePullback hj (preimage_side ha b) (hs b) r α) hA hA₁
        (fun k c Φ h => isLogSum_restriction hj hinj ho ha h) hf, fun pre post b I q α hα => ?_⟩
    have h0 : P b q α = (0 : ℝ) • P b q α := by
      rw [zero_smul]
      refine Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
      show Manifold.pullback (𝓡 n) (𝓡 n) j α.1 x v = 0
      rw [Manifold.pullback_apply, hα _ (mem_range_self x)]
      rfl
    rw [comap_mapFields, List.map_append, List.map_cons]
    show f (_ ++ ⟨Sum.inr (b, I, q), P b q α⟩ :: _) = 0
    rw [h0]
    exact (hf.1.2.1 _ _ (Sum.inr (b, I, q)) 0 _).trans
      (by rw [Algebra.smul_def, map_zero, zero_mul])
  · rw [hmap f hf, hmap f' hf'] at h
    rw [← hback f, h, hback]
  · have hf : comap (mapFields E) g ∈ stateSpace ι a₁ Empty Empty.elim oN₁ :=
      comap_mapFields_mem_stateSpace E (signedDerivative_extension hj ho ha hE hA) hA₁ hA
        (fun k c Φ h => isLogSum_extension hj hinj ho ha hE h) hg.1
    refine ⟨_, hf, (hmap _ hf).trans (funext fun l => ?_)⟩
    rw [comap_mapFields, comap_mapFields, List.map_map,
      List.map_congr_left (f := mapField E ∘ mapField P) (g := Union.fieldPart s) fun x _ => hEP x]
    exact Union.map_fieldPart_eq s hg.2 hg.1.1 [] l

end QuantisationTheory.BVBFV

end
