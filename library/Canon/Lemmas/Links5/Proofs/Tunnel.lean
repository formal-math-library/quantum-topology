import Canon.Lemmas.Links5.Proofs.Subfactor.Copy
import Canon.Published5.Tunnel.Witnesses.RelativeCommutant
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelExistence

/-!
# Tunnels of subfactors and the tunnels in the proofs

The proofs use tunnels of space-free II₁ factors, with a real parameter `λ`. For a trace-preserving
isomorphism `θ` of such a factor `M'` onto a von Neumann algebra `M` we compare them with
`Published5.IsTunnel` and `Published5.IsDownwardJonesProjection`.

* `Links5.isDownwardPair_iff`: a downward pair with `λ ≠ 0` is a downward Jones projection, and `λ`
  is the inverse of the index.
* `Links5.isTunnel_iff`: a tunnel in the proofs is a tunnel of a proper inclusion `N ⊂ M`, and `λ`
  is the inverse of the index. The constant tunnel of `M ⊆ M` is the only one that is left out.
* `Links5.isTunnel_standardForm_iff`, `Links5.exists_isTunnel_of_isTunnel`: every tunnel in the
  proofs is one on a Hilbert space, and every tunnel of a proper inclusion comes from one in the
  proofs.
-/

universe u v

namespace Links5

open VonNeumannAlgebra Published5
open Canon.FiniteVonNeumannAlgebra (tr tr_one tr_mul_comm)
open Canon.Subfactor.PopaClassification (IsDownwardPair relComm)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {M' : Type v} [CStarAlgebra M'] [Canon.FiniteVonNeumannAlgebra M']
  [Canon.IIOneFactor M'] {τ : (H →L[ℂ] H) → ℂ} {θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra}
  {R Q : VonNeumannAlgebra H} {R' Q' : Canon.Subfactor M'}

omit [Canon.FiniteVonNeumannAlgebra M'] [Canon.IIOneFactor M'] in
/-- The isomorphism `θ` preserves and reflects projections. -/
theorem isStarProjection_coe_iff {e : M'} :
    IsStarProjection (θ e : H →L[ℂ] H) ↔ IsStarProjection e := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => (h.map θ).map M.toStarSubalgebra.subtype⟩
  · refine EquivLike.injective θ (Subtype.ext ?_)
    rw [map_mul]
    exact h.isIdempotentElem.eq
  · refine EquivLike.injective θ (Subtype.ext ?_)
    rw [map_star]
    exact h.isSelfAdjoint.star_eq

/-- **Downward Jones projections.** A projection of expectation `λ ≠ 0` that pushes `R'` down to
`Q'` is a downward Jones projection of the corresponding factors, and `λ` is the inverse of their
index. -/
theorem isDownwardPair_iff (hτ : IsCopy τ θ) (hR : Corresponds θ R R') (hQ : Corresponds θ Q Q')
    {lam : ℝ} {e : M'} : IsDownwardPair lam R' Q' e ∧ lam ≠ 0 ↔
      IsDownwardJonesProjection Q R (θ e) ∧ lam = (jonesIndex Q R).toReal⁻¹ := by
  obtain ⟨t, ht⟩ := exists_linearMap_eq_of_isTrace hτ.1
  have htM : M.IsTrace (fun x => t x) := hτ.1.of_forall_eq ht
  have htr : ∀ x : M', t (θ x) = tr x := fun x => (ht _ (θ x).2).trans (hτ.2 x).symm
  constructor
  · rintro ⟨h, hlam⟩
    have h1 : IsDownwardJonesProjection Q R (θ e) := by
      refine isDownwardJonesProjection_iff_isMarkovProjection.2 ⟨hQ.isIIOneFactor hτ,
        hR.isIIOneFactor hτ, t, lam, (hQ.subset_iff hR).1 h.subset, (hR.isIIOneFactor hτ).1,
        htM.of_le hR.1, (hR.2 e).2 h.mem, isStarProjection_coe_iff.2 h.isStarProjection,
        Complex.ofReal_ne_zero.2 hlam, fun z hz => ?_, fun x hx => ?_⟩
      · obtain ⟨z, hz', rfl⟩ := hQ.exists_eq hz
        have h2 : (θ e : H →L[ℂ] H) * θ z = θ (e * z) := by rw [map_mul]; rfl
        rw [h2, htr, htr, tr_mul_comm, h.tr_mul_proj hz']
      · obtain ⟨x, hx', rfl⟩ := hR.exists_eq hx
        obtain ⟨s, hs, hxs⟩ := h.push x hx'
        refine ⟨θ s, (hQ.2 s).2 hs, ?_⟩
        have h2 := congrArg (fun y => (θ y : H →L[ℂ] H)) hxs
        simpa only [map_mul, MulMemClass.coe_mul] using h2
    refine ⟨h1, Complex.ofReal_injective ?_⟩
    rw [← h1.trace_eq (hτ.1.of_le hR.1), ← hτ.2, ← one_mul e, h.tr_mul_proj (one_mem Q'), tr_one,
      mul_one]
  · rintro ⟨h, rfl⟩
    have hm := h.isMarkovProjection (htM.of_le hR.1)
    refine ⟨⟨(hQ.subset_iff hR).2 hm.le, isStarProjection_coe_iff.1 hm.isStarProjection,
      (hR.2 e).1 hm.mem, ?_, fun x hx => ?_⟩, Complex.ofReal_ne_zero.1 hm.ne_zero⟩
    · refine congrArg Subtype.val (Q'.condExp_eq_of_trace_mul
        (a := ⟨_, SMulMemClass.smul_mem _ (one_mem Q')⟩) fun z => ?_)
      have h2 := hm.tr_mul (θ z) ((hQ.2 z).2 z.2)
      have h3 : (θ e : H →L[ℂ] H) * θ z = θ (e * z) := by rw [map_mul]; rfl
      rw [h3, htr, htr] at h2
      rw [tr_mul_comm _ e, h2, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
    · obtain ⟨y, hy, hxy⟩ := hm.exists_mul_eq _ ((hR.2 x).2 hx)
      obtain ⟨s, hs, rfl⟩ := hQ.exists_eq hy
      refine ⟨s, hs, θ.injective (Subtype.ext ?_)⟩
      rw [map_mul, map_mul]
      exact hxy

/-- The commutant of the projection of a pair, in the smaller algebra, is the next term below: the
projection compresses to it. -/
theorem compress_eq {lam : ℝ} {e : M'} (h : IsDownwardPair lam R' Q' e) (hlam : 0 < lam)
    {P' : Canon.Subfactor M'} (hP : ∀ y, y ∈ P' ↔ y ∈ Q' ∧ y * e = e * y) {a : M'} (ha : a ∈ Q') :
    e * a * e = (P'.condExp a : M') * e := by
  obtain ⟨P, f, hf, hcomm, hcorner⟩ := h.exists_next hlam
  have hee := h.isStarProjection.isIdempotentElem.eq
  have hPP : P' = P := SetLike.ext fun y => by
    refine (hP y).trans ⟨fun ⟨hy, hye⟩ => ?_, fun hy => ⟨hf.subset hy, hcomm y hy⟩⟩
    have h1 := hcorner y hy
    rw [← hye, mul_assoc, hee] at h1
    rw [h.mul_proj_injective hlam hy (hf.subset (P.condExp y).2) h1]
    exact (P.condExp y).2
  rw [hPP]
  exact hcorner a ha

/-- **Tunnels.** A tunnel below `M'` is a tunnel of a proper inclusion of the corresponding factors,
and `λ` is the inverse of the index. -/
theorem isTunnel_iff (hτ : IsCopy τ θ) {P : ℕ → VonNeumannAlgebra H}
    {S : ℕ → Canon.Subfactor M'} (hP : ∀ k, Corresponds θ (P k) (S k)) {e : ℕ → M'} {lam : ℝ} :
    Canon.Subfactor.PopaClassification.IsTunnel S e lam ↔
      Published5.IsTunnel (P 1) M P (fun k => θ (e k)) ∧ P 1 ≠ M ∧
        lam = (jonesIndex (P 1) M).toReal⁻¹ := by
  constructor
  · intro h
    have hp : ∀ k, IsDownwardPair lam (S k) (S (k + 1)) (e k) := fun k =>
      ⟨h.antitone k, h.isStarProjection k, h.mem k, h.condExp_proj k,
        fun x hx => h.exists_mul_proj_eq k hx⟩
    have h0 : P 0 = M := le_antisymm (hP 0).1 fun x hx => by
      have h1 : (θ (θ.symm ⟨x, hx⟩) : H →L[ℂ] H) = x :=
        congrArg Subtype.val (θ.apply_symm_apply ⟨x, hx⟩)
      exact h1 ▸ ((hP 0).2 _).2 (h.top _)
    have hd := fun k => (isDownwardPair_iff hτ (hP k) (hP (k + 1))).1 ⟨hp k, h.lam_pos.ne'⟩
    have hidx : lam = (jonesIndex (P 1) M).toReal⁻¹ := h0 ▸ (hd 0).2
    refine ⟨isTunnel_iff_isDownwardJonesProjection.2 ⟨h0, rfl, fun k => ⟨(hd k).1, fun x => ?_⟩⟩,
      fun h1 => ?_, hidx⟩
    · constructor
      · intro hx
        obtain ⟨x, hx', rfl⟩ := (hP (k + 2)).exists_eq hx
        have h1 := congrArg (fun y => (θ y : H →L[ℂ] H)) (h.commute k x hx')
        rw [map_mul, map_mul] at h1
        exact ⟨((hP (k + 1)).2 x).2 (h.antitone (k + 1) hx'), h1.symm⟩
      · rintro ⟨hx, hxe⟩
        obtain ⟨x, hx', rfl⟩ := (hP (k + 1)).exists_eq hx
        have hxe' : e k * x = x * e k := EquivLike.injective θ (Subtype.ext (by
          rw [map_mul, map_mul]; exact hxe))
        have h1 := h.corner k x hx'
        rw [hxe', mul_assoc, (h.isStarProjection k).isIdempotentElem.eq] at h1
        rw [(hp k).mul_proj_injective h.lam_pos hx'
          (h.antitone (k + 1) ((S (k + 2)).condExp x).2) h1]
        exact ((hP (k + 2)).2 _).2 ((S (k + 2)).condExp x).2
    · have hM := (hP 0).isIIOneFactor hτ
      rw [h0] at hM
      rw [h1, Subfactor.jonesIndex_self hM.2.2, ENNReal.toReal_one, inv_one] at hidx
      exact h.lam_lt_one.ne hidx
  · rintro ⟨h, hne, hlam⟩
    have hp : ∀ k, IsDownwardPair lam (S k) (S (k + 1)) (e k) ∧ lam ≠ 0 := fun k =>
      (isDownwardPair_iff hτ (hP k) (hP (k + 1))).2 ⟨h.isDownwardJonesProjection k, by
        rw [h.jonesIndex_eq k, hlam]⟩
    have hpos : 0 < lam := lt_of_le_of_ne (by rw [hlam]; positivity) (hp 0).2.symm
    have hmem : ∀ k y, y ∈ S (k + 2) ↔ y ∈ S (k + 1) ∧ y * e k = e k * y := fun k y => by
      rw [← (hP (k + 2)).2, h.mem_iff k, (hP (k + 1)).2]
      refine and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩
      · refine EquivLike.injective θ (Subtype.ext ?_)
        rw [map_mul, map_mul]
        exact h1.symm
      · have h2 := congrArg (fun y => (θ y : H →L[ℂ] H)) h1
        rw [map_mul, map_mul] at h2
        exact h2.symm
    exact
      { antitone := fun k => (hp k).1.subset
        top := fun x => ((hP 0).2 x).1 (by rw [h.2.2.2.1]; exact (θ x).2)
        lam_pos := hpos
        lam_lt_one := by
          have h1 : tr (star (1 - e 0) * (1 - e 0)) = ((1 - lam : ℝ) : ℂ) := by
            have h2 := (hp 0).1.tr_mul_proj (one_mem _)
            rw [one_mul, tr_one, mul_one] at h2
            rw [(hp 0).1.isStarProjection.one_sub.isSelfAdjoint.star_eq,
              (hp 0).1.isStarProjection.one_sub.isIdempotentElem.eq, map_sub, tr_one, h2]
            push_cast
            rfl
          have h3 : 1 - e 0 ≠ 0 := fun h3 => hne (by
            rw [← h.2.2.2.1]
            refine (h.isDownwardJonesProjection 0).eq_one_iff.1 ?_
            rw [← sub_eq_zero.1 h3, map_one]
            rfl)
          have h4 := Canon.FiniteVonNeumannAlgebra.tr_star_mul_self_pos _ h3
          rw [h1] at h4
          exact sub_pos.1 (by exact_mod_cast h4)
        isStarProjection := fun k => (hp k).1.isStarProjection
        mem := fun k => (hp k).1.mem
        commute := fun k y hy => ((hmem k y).1 hy).2
        condExp_proj := fun k => (hp k).1.condExp_proj
        corner := fun k a ha => compress_eq (hp k).1 hpos (hmem k) ha
        span := fun k x hx => (hp k).1.span hpos hx
        finiteDimensional := fun i j _ => by
          have h1 := h.finite_relativeCommutant j
          have hc : ∀ x ∈ relComm S i j, ∀ y ∈ P j, y * (θ x : H →L[ℂ] H) = θ x * y := by
            intro x hx y hy
            obtain ⟨y, hy', rfl⟩ := (hP j).exists_eq hy
            have h2 := congrArg (fun y => (θ y : H →L[ℂ] H))
              ((Canon.Subfactor.PopaClassification.mem_relComm_iff.1 hx).2 y hy')
            simpa only [map_mul, MulMemClass.coe_mul] using h2
          let g : relComm S i j →ₗ[ℂ]
              Subfactor.relativeCommutant (P j).toStarSubalgebra M.toStarSubalgebra :=
            { toFun := fun x => ⟨θ (x : M'), (StarSubalgebra.mem_centralizer_iff ℂ).2 fun y hy =>
                ⟨hc x x.2 y hy, hc x x.2 _ (star_mem hy)⟩, (θ (x : M')).2⟩
              map_add' := fun x y => Subtype.ext
                (congrArg (fun z : M.toStarSubalgebra => (z : H →L[ℂ] H)) (map_add θ (x : M') y))
              map_smul' := fun c x => Subtype.ext
                (congrArg (fun z : M.toStarSubalgebra => (z : H →L[ℂ] H)) (map_smul θ c (x : M'))) }
          exact FiniteDimensional.of_injective g fun x y hxy => Subtype.ext (EquivLike.injective θ
            (Subtype.ext (congrArg (fun z : Subfactor.relativeCommutant (P j).toStarSubalgebra
              M.toStarSubalgebra => (z : H →L[ℂ] H)) hxy))) }

/-- A tunnel below a space-free II₁ factor is a tunnel of a proper inclusion of von Neumann algebras
on the `L²` space of the factor, and `λ` is the inverse of the index. -/
theorem isTunnel_standardForm_iff {S : ℕ → Canon.Subfactor M'} {e : ℕ → M'} {lam : ℝ} :
    Canon.Subfactor.PopaClassification.IsTunnel S e lam ↔
      Published5.IsTunnel (standardForm (S 1)) (standardForm (Canon.Subfactor.self M'))
        (fun k => standardForm (S k)) (fun k => Canon.FiniteVonNeumannAlgebra.leftMul (e k)) ∧
      standardForm (S 1) ≠ standardForm (Canon.Subfactor.self M') ∧
      lam = (jonesIndex (standardForm (S 1)) (standardForm (Canon.Subfactor.self M'))).toReal⁻¹ :=
  isTunnel_iff isCopy_standardEquiv fun k => corresponds_standardEquiv (S k)

/-- Every tunnel of a proper inclusion of factors of type II₁ comes from a tunnel in the proofs. -/
theorem exists_isTunnel_of_isTunnel {N : VonNeumannAlgebra H} {P : ℕ → VonNeumannAlgebra H}
    {p : ℕ → H →L[ℂ] H} (h : Published5.IsTunnel N M P p) (hne : N ≠ M) :
    ∃ (M' : Type u) (_ : CStarAlgebra M') (_ : Canon.FiniteVonNeumannAlgebra M')
      (_ : Canon.IIOneFactor M') (τ : (H →L[ℂ] H) → ℂ) (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra)
      (S : ℕ → Canon.Subfactor M') (e : ℕ → M'), IsCopy τ θ ∧ (∀ k, Corresponds θ (P k) (S k)) ∧
        (∀ k, (θ (e k) : H →L[ℂ] H) = p k) ∧
        Canon.Subfactor.PopaClassification.IsTunnel S e (jonesIndex N M).toReal⁻¹ := by
  have hM := h.2.1
  obtain ⟨τ, hτ⟩ := hM.2.2
  obtain ⟨M', _, _, _, θ, -, htr, -⟩ := exists_other_model hM hM le_rfl hτ
  have hle : ∀ k, P k ≤ M := fun k => by
    induction k with
    | zero => exact h.2.2.2.1.le
    | succ k ih => exact (h.2.2.2.2.2.1 k).trans ih
  have hθ : IsCopy τ θ := ⟨hτ, htr⟩
  choose S hS using fun k => exists_corresponds hθ hM (h.isIIOneFactor k) (hle k)
  choose e he using fun k => θ.surjective ⟨p k, hle k (h.isDownwardJonesProjection k).2.2.2.2.1⟩
  have he' : ∀ k, (θ (e k) : H →L[ℂ] H) = p k := fun k => congrArg Subtype.val (he k)
  refine ⟨M', _, _, _, τ, θ, S, e, hθ, hS, he', (isTunnel_iff hθ hS).2 ?_⟩
  rw [h.2.2.2.2.1, funext he']
  exact ⟨h, hne, rfl⟩

end Links5
