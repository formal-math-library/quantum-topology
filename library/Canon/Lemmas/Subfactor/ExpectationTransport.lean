import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Lemmas.Subfactor.Transport.Order
import Canon.Lemmas.VonNeumann.NormalHom.Factor

/-!
# Expectations and their index along isomorphisms

A `*`-isomorphism `e` of von Neumann algebras `M`, `Q` on possibly different Hilbert spaces that
carries the subalgebra `N` onto `P` carries conditional expectations of `M` onto `N` to conditional
expectations of `Q` onto `P`, preserving normality, faithfulness and the index.  So the index of
an inclusion does not depend on the representation.

## Main results

* `Subfactor.IsExpectation.exists_transport`: the transported expectation.
* `Subfactor.kosakiIndex_eq_of_starAlgEquiv`: Kosaki's index is an isomorphism invariant.
* `Subfactor.IsExpectation.exists_transport_kosakiIndex`: both together.
* `Subfactor.IsExpectation.exists_image_kosakiIndex`: transport along an injective normal
  representation of an ambient algebra, onto a generated subalgebra.
-/

open scoped ENNReal NNReal

namespace Subfactor

open VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M N : VonNeumannAlgebra H} {Q P : VonNeumannAlgebra K}
  {e : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra}
  {E : (H →L[ℂ] H) → H →L[ℂ] H} {F : (K →L[ℂ] K) → K →L[ℂ] K}

/-- An expectation is monotone on its algebra. -/
theorem IsExpectation.map_mono (hE : IsExpectation N M E) {x y : H →L[ℂ] H} (hx : x ∈ M)
    (hy : y ∈ M) (h : x ≤ y) : E x ≤ E y := by
  rw [← sub_nonneg, ← hE.map_sub hy hx]
  exact hE.map_nonneg (sub_mem hy hx) (sub_nonneg.2 h)

/-- An isomorphism carrying `N` into `P` has an inverse carrying `P` into `N`. -/
theorem coe_symm_mem_iff (hNP : ∀ x, (e x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N)
    (y : Q.toStarSubalgebra) : (e.symm y : H →L[ℂ] H) ∈ N ↔ (y : K →L[ℂ] K) ∈ P := by
  rw [← hNP, e.apply_symm_apply]

/-- A conditional expectation is carried along an isomorphism. -/
theorem IsExpectation.exists_transport (hE : IsExpectation N M E)
    (e : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra) (hP : P ≤ Q)
    (hNP : ∀ x, (e x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N) :
    ∃ F : (K →L[ℂ] K) → K →L[ℂ] K, IsExpectation P Q F ∧
      ∀ x : M.toStarSubalgebra, F (e x) = e ⟨E x, hE.map_mem' x.2⟩ := by
  classical
  let F : (K →L[ℂ] K) → K →L[ℂ] K := fun y =>
    if hy : y ∈ Q then e ⟨E (e.symm ⟨y, hy⟩), hE.map_mem' (e.symm ⟨y, hy⟩).2⟩ else 0
  have hF : ∀ x : M.toStarSubalgebra, F (e x) = e ⟨E x, hE.map_mem' x.2⟩ := fun x => by
    simp only [F]
    rw [dif_pos (show (e x : K →L[ℂ] K) ∈ Q from (e x).2)]
    simp only [Subtype.coe_eta, e.symm_apply_apply]
  have hsurj : ∀ y ∈ Q, ∃ x : M.toStarSubalgebra, (e x : K →L[ℂ] K) = y := fun y hy =>
    ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  refine ⟨F, ⟨hP, fun y hy => ?_, fun y hy z hz => ?_, fun c y hy => ?_, fun y hy h0 => ?_,
    fun a ha y hy b hb => ?_, fun a ha => ?_⟩, hF⟩
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [hF, hNP]
    exact hE.map_mem x.2
  · obtain ⟨x, rfl⟩ := hsurj y hy
    obtain ⟨x', rfl⟩ := hsurj z hz
    rw [← AddMemClass.coe_add, ← _root_.map_add, hF, hF, hF, ← AddMemClass.coe_add, ← _root_.map_add]
    exact congrArg (fun t => (e t : K →L[ℂ] K)) (Subtype.ext (hE.map_add x.2 x'.2))
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [← SetLike.val_smul, ← _root_.map_smul, hF, hF, ← SetLike.val_smul, ← _root_.map_smul]
    exact congrArg (fun t => (e t : K →L[ℂ] K)) (Subtype.ext (hE.map_smul c x.2))
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [hF]
    refine starAlgEquiv_nonneg e (hE.map_nonneg x.2 ?_)
    have := (starAlgEquiv_le_iff e 0 x).1 (by rwa [_root_.map_zero, ZeroMemClass.coe_zero])
    simpa using this
  · obtain ⟨a', rfl⟩ := hsurj a (hP ha)
    obtain ⟨b', rfl⟩ := hsurj b (hP hb)
    obtain ⟨x, rfl⟩ := hsurj y hy
    rw [← MulMemClass.coe_mul, ← MulMemClass.coe_mul, ← _root_.map_mul, ← _root_.map_mul, hF, hF,
      ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, ← _root_.map_mul, ← _root_.map_mul]
    exact congrArg (fun t => (e t : K →L[ℂ] K))
      (Subtype.ext (hE.map_mul_mul ((hNP a').1 ha) x.2 ((hNP b').1 hb)))
  · obtain ⟨a', rfl⟩ := hsurj a (hP ha)
    rw [hF]
    exact congrArg (fun t => (e t : K →L[ℂ] K)) (Subtype.ext (hE.map_of_mem ((hNP a').1 ha)))

section Transported

variable (hE : IsExpectation N M E)
  (hF : ∀ x : M.toStarSubalgebra, F (e x) = e ⟨E x, hE.map_mem' x.2⟩)

include hF

/-- The transport of a faithful expectation is faithful. -/
theorem IsFaithfulOn.of_starAlgEquiv (h : IsFaithfulOn M E) : IsFaithfulOn Q F := by
  intro y hy h0
  obtain ⟨x, hx⟩ := EquivLike.surjective e ⟨y, hy⟩
  have hx' : (e x : K →L[ℂ] K) = y := congrArg Subtype.val hx
  rw [← hx', ← StarMemClass.coe_star, ← StarHomClass.map_star, ← MulMemClass.coe_mul, ← _root_.map_mul, hF] at h0
  have hzero : (⟨E ((star x * x : M.toStarSubalgebra) : H →L[ℂ] H),
      hE.map_mem' (star x * x).2⟩ : M.toStarSubalgebra) = 0 :=
    (EquivLike.injective e) (Subtype.ext (by rw [h0, _root_.map_zero]; rfl))
  have : x = 0 := Subtype.ext (h _ x.2 (congrArg Subtype.val hzero))
  rw [← hx', this, _root_.map_zero, ZeroMemClass.coe_zero]

/-- The transport of a normal expectation is normal. -/
theorem IsNormalOn.of_starAlgEquiv (h : IsNormalOn M E) : IsNormalOn Q F := by
  intro s hs hne hdir y hy
  have hyQ : y ∈ Q := Q.mem_of_isLUB hs hne hdir hy
  let t : Set Q.toStarSubalgebra := {a | (a : K →L[ℂ] K) ∈ s}
  have ht : Subtype.val '' t = s := by
    ext a
    exact ⟨fun ⟨b, hb, hba⟩ => hba ▸ hb, fun ha => ⟨⟨a, hs ha⟩, ha, rfl⟩⟩
  have htne : t.Nonempty := let ⟨a, ha⟩ := hne; ⟨⟨a, hs ha⟩, ha⟩
  have htdir : DirectedOn (fun a b : Q.toStarSubalgebra => (a : K →L[ℂ] K) ≤ b) t := by
    intro a ha b hb
    obtain ⟨c, hc, hac, hbc⟩ := hdir _ ha _ hb
    exact ⟨⟨c, hs hc⟩, hc, hac, hbc⟩
  -- pulled back to `M`
  set x := e.symm ⟨y, hyQ⟩ with hx
  have hlub : IsLUB ((fun a => (e.symm a : H →L[ℂ] H)) '' t) x :=
    isLUB_starAlgEquiv e.symm htne htdir (P := ⟨y, hyQ⟩) (by rw [ht]; exact hy)
  have hdirM : DirectedOn (· ≤ ·) ((fun a => (e.symm a : H →L[ℂ] H)) '' t) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hac, hbc⟩ := htdir a ha b hb
    exact ⟨_, ⟨c, hc, rfl⟩, (starAlgEquiv_le_iff e.symm a c).2 hac,
      (starAlgEquiv_le_iff e.symm b c).2 hbc⟩
  have hElub := h _ (by rintro _ ⟨a, -, rfl⟩; exact (e.symm a).2) (htne.image _) hdirM _ hlub
  -- pushed forward to `Q`
  let u : Set M.toStarSubalgebra :=
    (fun a => ⟨E (e.symm a : H →L[ℂ] H), hE.map_mem' (e.symm a).2⟩) '' t
  have hu : Subtype.val '' u = E '' ((fun a => (e.symm a : H →L[ℂ] H)) '' t) := by
    rw [Set.image_image, Set.image_image]
  have hudir : DirectedOn (fun a b : M.toStarSubalgebra => (a : H →L[ℂ] H) ≤ b) u := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hac, hbc⟩ := htdir a ha b hb
    exact ⟨_, ⟨c, hc, rfl⟩,
      hE.map_mono (e.symm a).2 (e.symm c).2 ((starAlgEquiv_le_iff e.symm a c).2 hac),
      hE.map_mono (e.symm b).2 (e.symm c).2 ((starAlgEquiv_le_iff e.symm b c).2 hbc)⟩
  have hres := isLUB_starAlgEquiv e (htne.image _) hudir (P := ⟨E x, hE.map_mem' x.2⟩)
    (by rw [hu]; exact hElub)
  have hFy : ∀ a : Q.toStarSubalgebra,
      F a = e ⟨E (e.symm a), hE.map_mem' (e.symm a).2⟩ := fun a => by
    conv_lhs => rw [← e.apply_symm_apply a]
    exact hF _
  rw [← hFy ⟨y, hyQ⟩, Set.image_image] at hres
  have him : F '' s =
      (fun a : Q.toStarSubalgebra => (e ⟨E (e.symm a), hE.map_mem' (e.symm a).2⟩ : K →L[ℂ] K))
        '' t := by
    rw [← ht, Set.image_image]
    exact Set.image_congr fun a _ => hFy a
  rwa [him]

/-- A transported expectation has no larger index. -/
theorem quasiBasisIndex_le_of_starAlgEquiv : quasiBasisIndex Q F ≤ quasiBasisIndex M E := by
  refine le_iInf₂ fun r hr => ?_
  obtain ⟨n, b, ⟨hbM, hb⟩, hsum⟩ := hr
  let b' : Fin n → M.toStarSubalgebra := fun i => ⟨b i, hbM i⟩
  refine iInf₂_le r ⟨n, fun i => e (b' i), ⟨fun i => (e _).2, fun y hy => ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := EquivLike.surjective e ⟨y, hy⟩
    have hx' : (e x : K →L[ℂ] K) = y := congrArg Subtype.val hx
    subst hx'
    simp only [← StarMemClass.coe_star, ← map_star, ← MulMemClass.coe_mul, ← map_mul, hF]
    rw [← AddSubmonoidClass.coe_finsetSum, ← map_sum]
    refine congrArg (fun t => (e t : K →L[ℂ] K)) (Subtype.ext ?_)
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hb _ x.2
  · simp only [← StarMemClass.coe_star, ← map_star, ← MulMemClass.coe_mul, ← map_mul]
    rw [← AddSubmonoidClass.coe_finsetSum, ← map_sum,
      show ∑ i, b' i * star (b' i) = (r : ℂ) • (1 : M.toStarSubalgebra) from Subtype.ext
        (by rw [AddSubmonoidClass.coe_finsetSum]; exact hsum),
      map_smul, map_one]
    rfl

/-- An expectation and its transport have the same index. -/
theorem quasiBasisIndex_eq_of_starAlgEquiv (hE' : IsExpectation P Q F) :
    quasiBasisIndex Q F = quasiBasisIndex M E := by
  refine le_antisymm (quasiBasisIndex_le_of_starAlgEquiv hE hF)
    (quasiBasisIndex_le_of_starAlgEquiv (e := e.symm) hE' fun y => ?_)
  have h := hF (e.symm y)
  rw [e.apply_symm_apply] at h
  have : (⟨F y, hE'.map_mem' y.2⟩ : Q.toStarSubalgebra) =
      e ⟨E (e.symm y), hE.map_mem' (e.symm y).2⟩ := Subtype.ext h
  rw [this, e.symm_apply_apply]

end Transported

/-- An isomorphism carries a trivial centre to a trivial centre. -/
theorem isFactorB_of_starAlgEquiv (hN : N.IsFactorB) (hNM : N ≤ M) (hP : P ≤ Q)
    (hNP : ∀ x, (e x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N) : P.IsFactorB := by
  intro z hz hz'
  have hzN := (coe_symm_mem_iff hNP ⟨z, hP hz⟩).2 hz
  obtain ⟨c, hc⟩ := hN _ hzN (mem_commutant_iff.2 fun a ha => by
    have h := mem_commutant_iff.1 hz' _ ((hNP ⟨a, hNM ha⟩).2 ha)
    have h2 : (⟨a, hNM ha⟩ : M.toStarSubalgebra) * e.symm ⟨z, hP hz⟩ =
        e.symm ⟨z, hP hz⟩ * ⟨a, hNM ha⟩ := EquivLike.injective e <| by
      rw [map_mul, map_mul, e.apply_symm_apply]
      exact Subtype.ext h
    exact congrArg Subtype.val h2)
  have h3 : e.symm ⟨z, hP hz⟩ = c • (1 : M.toStarSubalgebra) := Subtype.ext hc
  refine ⟨c, ?_⟩
  have h4 := congrArg e h3
  rw [e.apply_symm_apply, map_smul, map_one] at h4
  exact congrArg Subtype.val h4

/-- A nonzero algebra of operators acts on a nonzero space. -/
theorem nontrivial_of_starAlgEquiv (e : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra) [Nontrivial H] : Nontrivial K := by
  by_contra hK
  rw [not_nontrivial_iff_subsingleton] at hK
  have h : e 1 = e 0 := Subtype.ext (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _)
  have h1 : (1 : H →L[ℂ] H) = 0 := congrArg Subtype.val ((EquivLike.injective e) h)
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact hv (congrArg (fun T : H →L[ℂ] H => T v) h1)

/-- **Kosaki's index is invariant under isomorphisms of inclusions.** -/
theorem kosakiIndex_eq_of_starAlgEquiv (hE : IsExpectation N M E) (hE' : IsExpectation P Q F)
    (hNP : ∀ x, (e x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N)
    (hF : ∀ x : M.toStarSubalgebra, F (e x) = e ⟨E x, hE.map_mem' x.2⟩) :
    kosakiIndex P Q F = kosakiIndex N M E := by
  have hsymm := coe_symm_mem_iff hNP
  have hiff : (Nontrivial K ∧ P.IsFactorB ∧ Q.IsFactorB ∧ IsExpectation P Q F) ↔
      (Nontrivial H ∧ N.IsFactorB ∧ M.IsFactorB ∧ IsExpectation N M E) := by
    constructor
    · rintro ⟨hK, h1, h2, -⟩
      exact ⟨nontrivial_of_starAlgEquiv e.symm, isFactorB_of_starAlgEquiv h1 hE'.le hE.le hsymm,
        isFactorB_of_starAlgEquiv (e := e.symm) h2 le_rfl le_rfl fun y => by simp, hE⟩
    · rintro ⟨hH, h1, h2, -⟩
      exact ⟨nontrivial_of_starAlgEquiv e, isFactorB_of_starAlgEquiv h1 hE.le hE'.le hNP,
        isFactorB_of_starAlgEquiv (e := e) h2 le_rfl le_rfl fun x => by simp, hE'⟩
  unfold kosakiIndex
  rw [quasiBasisIndex_eq_of_starAlgEquiv hE hF hE']
  exact iInf_congr_Prop hiff fun _ => rfl

/-- An expectation is carried along an isomorphism with its normality and its index. -/
theorem IsExpectation.exists_transport_kosakiIndex (hE : IsExpectation N M E)
    (e : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra) (hP : P ≤ Q)
    (hNP : ∀ x, (e x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N) :
    ∃ F : (K →L[ℂ] K) → K →L[ℂ] K, IsExpectation P Q F ∧
      (IsNormalOn M E → IsNormalOn Q F) ∧ (IsFaithfulOn M E → IsFaithfulOn Q F) ∧
      kosakiIndex P Q F = kosakiIndex N M E := by
  obtain ⟨F, hE', hF⟩ := hE.exists_transport e hP hNP
  exact ⟨F, hE', .of_starAlgEquiv hE hF, .of_starAlgEquiv hE hF,
    kosakiIndex_eq_of_starAlgEquiv hE hE' hNP hF⟩

universe u

/-- An injective normal representation `χ` of an algebra `R` carries an expectation of an
intermediate algebra `M` onto the algebra generated by `G` to an expectation of the image of `M`
onto the algebra generated by `χ '' G`, with its normality and index. -/
theorem IsExpectation.exists_image_kosakiIndex {H K : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {R M : VonNeumannAlgebra H} {Q : VonNeumannAlgebra K}
    {G : Set (H →L[ℂ] H)} {E : (H →L[ℂ] H) → H →L[ℂ] H}
    (hE : IsExpectation (generated G) M E) (χ : R.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hχ : IsNormalMap fun x => χ x) (hinj : Function.Injective χ) (hM : M ≤ R)
    (hQ : ∀ x, χ x ∈ Q ↔ (x : H →L[ℂ] H) ∈ M) (hsurj : ∀ T ∈ Q, ∃ x, χ x = T) :
    ∃ F : (K →L[ℂ] K) → K →L[ℂ] K,
      IsExpectation (generated (χ '' {y | (y : H →L[ℂ] H) ∈ G})) Q F ∧
      (IsNormalOn M E → IsNormalOn Q F) ∧
      kosakiIndex (generated (χ '' {y | (y : H →L[ℂ] H) ∈ G})) Q F
        = kosakiIndex (generated G) M E := by
  have hG : G ⊆ R := fun g hg => hM (hE.le (subset_generated G hg))
  let ψ : M.toStarSubalgebra →⋆ₐ[ℂ] Q.toStarSubalgebra :=
    (χ.comp (StarSubalgebra.inclusion fun T hT => hM hT)).codRestrict
      Q.toStarSubalgebra fun x => (hQ _).2 x.2
  have hψ : Function.Bijective ψ := by
    refine ⟨fun a b h => ?_, fun T => ?_⟩
    · exact Subtype.ext (congrArg Subtype.val (hinj (congrArg Subtype.val h)) :)
    · obtain ⟨x, hx⟩ := hsurj T T.2
      exact ⟨⟨x.1, (hQ x).1 (hx ▸ T.2)⟩, Subtype.ext hx⟩
  obtain ⟨F, hF, hFn, -, hFk⟩ := hE.exists_transport_kosakiIndex (StarAlgEquiv.ofBijective ψ hψ)
    (generated_le (by rintro _ ⟨y, hy, rfl⟩; exact (hQ y).2 (hE.le (subset_generated G hy))))
    fun x => IsNormalMap.mem_generated_image_iff χ hχ hinj hG _
  exact ⟨F, hF, hFn, hFk⟩

end Subfactor
