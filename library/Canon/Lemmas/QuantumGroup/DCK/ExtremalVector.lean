/-
Highest weight vectors of graded simple modules over the De Concini-Kac form, after a reflection.
-/
import Canon.Lemmas.QuantumGroup.DCK.Central
import Canon.Lemmas.QuantumGroup.DCK.DepthGrading
import Canon.Lemmas.QuantumGroup.DCK.PresentedMap
import Canon.Lemmas.QuantumGroup.Reducibility.ExtremalSigns

/-!
# Extremal vectors of modules over the specialised form

Let `v` be a highest weight vector of a graded simple module `L` over the specialised form `U_ζ`, at
a root of unity `ζ` of odd order `l`. The braid automorphism `T_i` gives a second action on `L`, and
its highest weight vector is the last vector `F_i ^ n v` of the string of `v` that is not zero.

* `Uq.IsGradedSimple.eq_zero_of_E_apply`: no other vector below `v` is killed by all `E_j`;
* `Uq.IsGradedSimple.apply_F_pow_eq_zero`: the central elements `F_i ^ l` act by zero;
* `Uq.F_pow_apply_ne_zero`, `Uq.stringE_apply_F_pow`: the string of `v` in direction `i`, in a
  representation of `U_ζ`;
* `Uq.IsHighest.comp_braidSpec_of_F_pow`: the last vector of the string of `v` that is not zero is a
  highest weight vector after `T_i`;
* `Uq.IsHighest.comp_braidSpec`: the highest weight vector after `T_i`, its depth and its weight.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} {k : Type v} [Field k] {C : CartanDatum I} {ζ : kˣ} {L : Type*}
  [AddCommGroup L] [Module k L] {ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End k L}
  {P : (I →₀ ℤ) → Submodule k L} {w : (I →₀ ℤ) →+ (I →₀ ℤ)} {γ : I →₀ ℤ} {v : L}
  {χ : (I →₀ ℤ) → k}

section Degrees

variable [Fintype I] [DecidableEq I]

/-- After the braid automorphism `T_i` the degrees are twisted by the reflection `s_i` too. -/
theorem IsDepthGrading.comp_braidSpec (hP : IsDepthGrading ρ P w) (hC : C.IsFiniteType)
    (hg : IsGoodValue C ζ) (i : I) :
    IsDepthGrading (ρ.comp (braidSpec hC hg i).toAlgHom) P
      (w.comp (C.rootLatticeReflection i)) where
  iSupIndep := hP.iSupIndep
  finite := hP.finite
  E_mem j δ y hy := by
    have h : braidSpec hC hg i (deConciniKacSpecialization.E k C ζ j) ∈ specPart hg _ :=
      ⟨_, braidE_mem_gradedPart i j, (specHom_braidE hg hC i j).trans (by rw [specHom_E])⟩
    exact hP.apply_mem hg h hy
  F_mem j δ y hy := by
    have h : braidSpec hC hg i (deConciniKacSpecialization.F k C ζ j) ∈ specPart hg _ :=
      ⟨_, braidF_mem_gradedPart i j, (specHom_braidF hg hC i j).trans (by rw [specHom_F])⟩
    exact hP.apply_mem hg h (by simpa using hy)
  K_mem μ δ y hy := by
    have h := specHom_K_rootLatticeReflection hg hC i μ
    rw [specHom_K, specHom_K] at h
    exact congrArg ρ h ▸ hP.K_mem _ δ y hy

/-- A graded simple module stays graded simple after `T_i`. -/
theorem IsGradedSimple.comp_braidSpec (hs : IsGradedSimple ρ P) (hC : C.IsFiniteType)
    (hg : IsGoodValue C ζ) (i : I) :
    IsGradedSimple (ρ.comp (braidSpec hC hg i).toAlgHom) P := fun δ y hy hy₀ N hN =>
  hs δ y hy hy₀ N fun u => by
    obtain ⟨x, rfl⟩ := (braidSpec hC hg i).surjective u
    exact hN x

end Degrees

section RankOne

variable (σ : Uq k ζ (RootDatum.rootLattice C) →ₐ[k] Module.End k L)

/-- The raising operator of a simple root on the vectors `F_i ^ r v`, if `E_i v = 0` and
`K_i v = c v`. -/
theorem E_apply_F_pow {i : I} {c : k} (hE : σ (E k ζ _ i) v = 0)
    (hK : σ (K k ζ _ (single i 1)) v = c • v) (r : ℕ) :
    (((ζ ^ C.d i : kˣ) : k) - ((ζ ^ C.d i : kˣ) : k)⁻¹) ^ 2 •
        σ (E k ζ _ i) (σ (F k ζ _ i ^ (r + 1)) v) =
      ((((ζ ^ C.d i : kˣ) : k) ^ (r + 1) - ((ζ ^ C.d i : kˣ) : k)⁻¹ ^ (r + 1)) *
        (((ζ ^ C.d i : kˣ) : k)⁻¹ ^ r * c - ((ζ ^ C.d i : kˣ) : k) ^ r * c⁻¹)) •
        σ (F k ζ _ i ^ r) v := by
  have ht := isQuantumSl2Triple_algHom σ i
  have hK' : σ (K k ζ _ (-single i 1)) v = c⁻¹ • v := by
    have h : v = c • σ (K k ζ _ (-single i 1)) v := by
      rw [← map_smul, ← hK]
      exact (DFunLike.congr_fun ht.K'_mul_K v).symm
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul] at h
      rw [h, map_zero, smul_zero]
    · exact (inv_smul_eq_iff₀ hc).2 h |>.symm
  have h := DFunLike.congr_fun (ht.E_mul_F_pow r) v
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply] at h
  rw [hE, map_zero, sub_zero, show (RootDatum.rootLattice C).root i = single i 1 from rfl, hK, hK',
    smul_smul, smul_smul, ← sub_smul, map_smul, smul_smul] at h
  rwa [map_pow, map_pow]

/-- The vector `F_i ^ n v` is not zero as long as no weight before it stops the string. -/
theorem F_pow_apply_ne_zero {i : I} {c : k} (hv : v ≠ 0) (hE : σ (E k ζ _ i) v = 0)
    (hK : σ (K k ζ _ (single i 1)) v = c • v) {n : ℕ}
    (hord : ∀ m, 0 < m → m ≤ n → (ζ ^ C.d i) ^ (2 * m) ≠ 1)
    (hc : ∀ m < n, c ^ 2 ≠ ((ζ ^ (2 * C.d i * m) : kˣ) : k)) : σ (F k ζ _ i ^ n) v ≠ 0 := by
  have hc₀ : c ≠ 0 := by
    rintro rfl
    have h := DFunLike.congr_fun (isQuantumSl2Triple_algHom σ i).K'_mul_K v
    rw [Module.End.mul_apply, show (RootDatum.rootLattice C).root i = single i 1 from rfl, hK,
      zero_smul, map_zero] at h
    exact hv h.symm
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    intro h
    have h' := E_apply_F_pow σ hE hK n
    rw [h, map_zero, smul_zero, eq_comm] at h'
    refine (smul_eq_zero.1 h').elim (fun h₁ => (mul_eq_zero.1 h₁).elim (fun h₂ => ?_) fun h₂ => ?_)
      (ih (fun m h₀ hm => hord m h₀ (hm.trans n.le_succ))
        fun m hm => hc m (hm.trans n.lt_succ_self))
    · refine hord (n + 1) n.succ_pos le_rfl (Units.ext ?_)
      rw [sub_eq_zero, inv_pow] at h₂
      rw [two_mul, pow_add, Units.val_mul, Units.val_pow_eq_pow_val]
      nth_rw 1 [h₂]
      simp
    · refine hc n n.lt_succ_self ?_
      rw [sub_eq_zero, inv_pow] at h₂
      rw [mul_comm 2, mul_assoc, pow_mul, mul_comm 2, pow_mul, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val]
      field_simp at h₂
      exact h₂

/-- The strings of `E_j` under `E_i` kill the vectors `F_i ^ b v`, if all `E_j` kill `v`. -/
theorem stringE_apply_F_pow {i j : I} (hij : i ≠ j) {c : k} (hg : IsGoodValue C ζ)
    (hE : ∀ j, σ (E k ζ _ j) v = 0) (hK : σ (K k ζ _ (single i 1)) v = c • v) (m b : ℕ) :
    σ (stringE k ζ C i j m) (σ (F k ζ _ i ^ b) v) = 0 := by
  induction m generalizing b with
  | zero =>
    have h : E k ζ (RootDatum.rootLattice C) j * F k ζ _ i ^ b = F k ζ _ i ^ b * E k ζ _ j :=
      Commute.pow_right (E_mul_F_comm hij.symm) b
    change σ (E k ζ _ j) _ = 0
    rw [← Module.End.mul_apply, ← map_mul, h, map_mul, Module.End.mul_apply, hE, map_zero]
  | succ m ih =>
    have h : ∃ (b' : ℕ) (a : k),
        σ (E k ζ _ i) (σ (F k ζ _ i ^ b) v) = a • σ (F k ζ _ i ^ b') v := by
      rcases b with - | b
      · exact ⟨0, 0, by simp [hE]⟩
      · have h := E_apply_F_pow σ (hE i) hK b
        rw [← eq_inv_smul_iff₀, smul_smul] at h
        · exact ⟨b, _, h⟩
        · have := hg.sub_inv_ne_zero i
          rw [Units.val_inv_eq_inv_val] at this
          exact pow_ne_zero 2 this
    obtain ⟨b', a, h⟩ := h
    rw [stringE, qString_succ, ← stringE, map_sub, map_smul, map_mul, map_mul,
      LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, ih,
      map_zero, h, map_smul, ih, smul_zero, smul_zero, sub_zero]

end RankOne

/-- In a graded simple module the only vector below `v` that all `E_j` kill is zero. -/
theorem IsGradedSimple.eq_zero_of_E_apply (hs : IsGradedSimple ρ P) (hg : IsGoodValue C ζ)
    (hw : Function.Injective w) (hP : IsDepthGrading ρ P w) (hv : v ∈ P γ) (hv₀ : v ≠ 0) {i : I}
    {n : ℕ} {y : L} (hy : y ∈ P (γ + (n + 1) • w (single i 1)))
    (hE : ∀ j, ρ (deConciniKacSpecialization.E k C ζ j) y = 0)
    (hK : ∀ μ, ∃ c : k, ρ (deConciniKacSpecialization.K k C ζ μ) y = c • y) : y = 0 := by
  classical
  by_contra hy₀
  let σ : Uq k ζ (RootDatum.rootLattice C) →ₐ[k] Module.End k L := ρ.comp (specHom hg)
  have hσE (j : I) : σ (E k ζ _ j) = ρ (deConciniKacSpecialization.E k C ζ j) :=
    congrArg ρ (specHom_E hg j)
  have hσK (μ : I →₀ ℤ) : σ (K k ζ _ μ) = ρ (deConciniKacSpecialization.K k C ζ μ) :=
    congrArg ρ (specHom_K hg μ)
  let z (l : List I) : L := σ (l.map (F k ζ (RootDatum.rootLattice C))).prod y
  have hz (j : I) (l : List I) : σ (F k ζ _ j) (z l) = z (j :: l) := by
    simp only [z, List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
  have hz₀ : z [] = y := by simp [z]
  have hzK (l : List I) (μ : I →₀ ℤ) : ∃ c : k, σ (K k ζ _ μ) (z l) = c • z l := by
    induction l with
    | nil => simpa only [hz₀, hσK] using hK μ
    | cons j l ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨((ζ ^ (-(RootDatum.rootLattice C).pairing j μ) : kˣ) : k) * c, ?_⟩
      rw [← hz, ← Module.End.mul_apply, ← map_mul, K_mul_F, map_smul, LinearMap.smul_apply, map_mul,
        Module.End.mul_apply, hc, map_smul, smul_smul]
  let N := Submodule.span k (Set.range z)
  have hzN (l : List I) : z l ∈ N := Submodule.subset_span ⟨l, rfl⟩
  have hNF (j : I) : N ≤ N.comap (σ (F k ζ _ j)) := Submodule.span_le.2 (by
    rintro _ ⟨l, rfl⟩
    change σ (F k ζ _ j) (z l) ∈ N
    exact hz j l ▸ hzN _)
  have hNK (μ : I →₀ ℤ) : N ≤ N.comap (σ (K k ζ _ μ)) := Submodule.span_le.2 (by
    rintro _ ⟨l, rfl⟩
    obtain ⟨c, hc⟩ := hzK l μ
    change σ (K k ζ _ μ) (z l) ∈ N
    exact hc ▸ N.smul_mem c (hzN l))
  have hNE (j : I) : N ≤ N.comap (σ (E k ζ _ j)) := Submodule.span_le.2 (by
    rintro _ ⟨l, rfl⟩
    change σ (E k ζ _ j) (z l) ∈ N
    induction l with
    | nil => simp [hz₀, hσE, hE]
    | cons a l ih =>
      rw [← hz, ← Module.End.mul_apply, ← map_mul]
      by_cases h : j = a
      · subst h
        rw [eq_add_of_sub_eq (E_mul_F_sub j), map_add, map_smul, map_sub, map_mul,
          LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
        exact add_mem (N.smul_mem _ (sub_mem (hNK _ (hzN l)) (hNK _ (hzN l)))) (hNF j ih)
      · rw [E_mul_F_comm h, map_mul]
        exact hNF a ih)
  have hN (x : Uq k ζ (RootDatum.rootLattice C)) : N ≤ N.comap (σ x) := by
    induction x using Uq.induction_on with
    | algebraMap r =>
      exact fun t ht => by simpa [Algebra.algebraMap_eq_smul_one] using N.smul_mem r ht
    | E j => exact hNE j
    | F j => exact hNF j
    | K μ => exact hNK μ
    | add a b ha hb =>
      exact fun t ht => by rw [Submodule.mem_comap, map_add]; exact add_mem (ha ht) (hb ht)
    | mul a b ha hb => exact fun t ht => by rw [Submodule.mem_comap, map_mul]; exact ha (hb ht)
  have htop : N = ⊤ := hs _ y hy hy₀ N (fun u => by
    obtain ⟨x, rfl⟩ := specHom_surjective hg u
    exact hN x) (hz₀ ▸ hzN [])
  have hσF (j : I) : σ (F k ζ _ j) = ρ (deConciniKacSpecialization.F k C ζ j) :=
    congrArg ρ (specHom_F hg j)
  have hdeg (l : List I) : ∃ m : I →₀ ℕ,
      z l ∈ P (γ + w ((n + 1) • single i 1 + m.mapRange (↑) Nat.cast_zero)) := by
    induction l with
    | nil => exact ⟨0, by rwa [hz₀, mapRange_zero, add_zero, map_nsmul]⟩
    | cons j l ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨m + single j 1, ?_⟩
      have h := hP.F_mem j _ _ hm
      rw [← hσF, hz, add_assoc, ← map_add, add_assoc] at h
      convert h
      ext a
      simp [single_apply]
  have hle : N ≤ ⨆ δ, ⨆ _ : δ ≠ γ, P δ := Submodule.span_le.2 (by
    rintro _ ⟨l, rfl⟩
    obtain ⟨m, hm⟩ := hdeg l
    refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (fun h => ?_) hm)
    have h := DFunLike.congr_fun ((map_eq_zero_iff w hw).1 (add_eq_left.1 h)) i
    simp at h
    omega)
  exact hv₀ (Submodule.disjoint_def.1 (hP.iSupIndep γ) v hv (hle (htop ▸ Submodule.mem_top)))

/-- The values of the elements `K_μ` on a highest weight vector are a character. -/
theorem IsHighest.exists_character (h : IsHighest ρ P γ v χ) (hg : IsGoodValue C ζ) :
    ∃ ψ : Multiplicative (I →₀ ℤ) →* kˣ, ∀ μ, χ μ = ψ (.ofAdd μ) := by
  have h₀ : χ 0 = 1 := smul_left_injective k h.ne_zero (by
    have h₁ := h.K_apply 0
    rw [← specHom_K hg, K_zero, map_one, map_one] at h₁
    simpa using h₁.symm)
  have h₁ (μ ν) : χ (μ + ν) = χ μ * χ ν := smul_left_injective k h.ne_zero (by
    have h₁ := h.K_apply (μ + ν)
    rw [← specHom_K hg, ← K_mul_K, map_mul, map_mul, specHom_K, specHom_K, Module.End.mul_apply,
      h.K_apply, map_smul, h.K_apply, smul_smul, mul_comm] at h₁
    exact h₁.symm)
  exact ⟨MonoidHom.toHomUnits ⟨⟨fun μ => χ μ.toAdd, h₀⟩, fun μ ν => h₁ _ _⟩, fun μ => rfl⟩

/-- The power `F_i ^ n` moves the depths by `n` times the image of `α_i`. -/
theorem IsDepthGrading.F_pow_mem (hP : IsDepthGrading ρ P w) (i : I) (n : ℕ) {δ : I →₀ ℤ} {y : L}
    (hy : y ∈ P δ) :
    ρ (deConciniKacSpecialization.F k C ζ i ^ n) y ∈ P (δ + n • w (single i 1)) := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, succ_nsmul, ← add_assoc]
    exact hP.F_mem i _ _ ih

variable [Fintype I] [DecidableEq I] {l : ℕ}

/-- At a root of unity of order `l` the central elements `F_i ^ l` act by zero. -/
theorem IsGradedSimple.apply_F_pow_eq_zero (hs : IsGradedSimple ρ P) (hC : C.IsFiniteType)
    (hg : IsGoodValue C ζ) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    (hζ : IsPrimitiveRoot (ζ : k) l) (hw : Function.Injective w) (hP : IsDepthGrading ρ P w)
    (hv : v ∈ P γ) (hv₀ : v ≠ 0) (i : I) :
    ρ (deConciniKacSpecialization.F k C ζ i ^ l) = 0 := by
  set f := deConciniKacSpecialization.F k C ζ i ^ l
  have hcomm (u : deConciniKacSpecialization k C ζ) : f * u = u * f := by
    obtain ⟨x, rfl⟩ := specHom_surjective hg u
    have h := congrArg (specHom hg) (F_pow_mul_comm hC hl hodd hd hζ i x)
    rwa [map_mul, map_mul, map_pow, specHom_F] at h
  have hex : ∃ m : ℕ, ρ (f ^ m) v = 0 := by
    by_contra! h
    refine Set.infinite_of_injective_forall_mem (s := {δ | P δ ≠ ⊥})
      (f := fun m : ℕ => γ + (l * m) • w (single i 1)) (fun a b hab => ?_)
      (fun m (h₀ : P _ = ⊥) => h m ?_) hP.finite
    · have h := congrArg (fun u => u i) (hw (a₁ := (l * a) • single i 1)
        (a₂ := (l * b) • single i 1) (by simpa only [map_nsmul] using add_left_cancel hab))
      simpa [(zero_lt_one.trans hl).ne'] using h
    · have h := hP.F_pow_mem i (l * m) hv
      rwa [h₀, Submodule.mem_bot, pow_mul] at h
  classical
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have h' := Nat.find_spec hex
    rw [h, pow_zero, map_one] at h'
    exact hv₀ h'
  have h₀ := Nat.find_spec hex
  rw [hm, pow_succ', map_mul, Module.End.mul_apply] at h₀
  refine LinearMap.ker_eq_top.1 (hs (γ + (l * m) • w (single i 1)) (ρ (f ^ m) v) ?_
    (Nat.find_min hex (hm ▸ m.lt_succ_self)) _ (fun u y hy => ?_) h₀)
  · rw [← pow_mul]
    exact hP.F_pow_mem i (l * m) hv
  · rw [Submodule.mem_comap, LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul, hcomm, map_mul,
      Module.End.mul_apply, LinearMap.mem_ker.1 hy, map_zero]

/-- **The last vector of a string after a reflection**: if `F_i ^ n v` is the last vector of the
string of a highest weight vector `v` that is not zero, it is a highest weight vector after the
braid automorphism `T_i`. -/
theorem IsHighest.comp_braidSpec_of_F_pow (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
    (h : IsHighest ρ P γ v χ) {i : I} {n : ℕ}
    (hn : ρ (deConciniKacSpecialization.F k C ζ i ^ n) v ≠ 0)
    (hn' : ρ (deConciniKacSpecialization.F k C ζ i ^ (n + 1)) v = 0) :
    IsHighest (ρ.comp (braidSpec hC hg i).toAlgHom) (fun _ => ⊤) 0
      (ρ (deConciniKacSpecialization.F k C ζ i ^ n) v) fun μ =>
        χ (C.rootLatticeReflection i μ) * ((ζ ^ (n * C.latticeForm (single i 1) μ) : kˣ) : k) := by
  let σ : Uq k ζ (RootDatum.rootLattice C) →ₐ[k] Module.End k L := ρ.comp (specHom hg)
  have hσF (m : ℕ) : ρ (deConciniKacSpecialization.F k C ζ i ^ m) = σ (F k ζ _ i ^ m) :=
    congrArg ρ ((congrArg (· ^ m) (specHom_F hg i)).symm.trans (map_pow (specHom hg) _ m).symm)
  have hE (j : I) : σ (E k ζ _ j) v = 0 :=
    (congrArg (fun x => ρ x v) (specHom_E hg j)).trans (h.E_apply j)
  have hK (μ : I →₀ ℤ) : σ (K k ζ _ μ) v = χ μ • v :=
    (congrArg (fun x => ρ x v) (specHom_K hg μ)).trans (h.K_apply μ)
  have hKF (μ : I →₀ ℤ) : σ (K k ζ _ μ) (σ (F k ζ _ i ^ n) v) =
      (((ζ ^ (-(RootDatum.rootLattice C).pairing i μ) : kˣ) : k) ^ n * χ μ) •
        σ (F k ζ _ i ^ n) v := by
    rw [← Module.End.mul_apply, ← map_mul, K_mul_F_pow, map_smul, LinearMap.smul_apply, map_mul,
      Module.End.mul_apply, hK, map_smul, smul_smul]
  refine ⟨Submodule.mem_top, hn, fun j => ?_, fun μ => ?_⟩
  · have h' : (ρ.comp (braidSpec hC hg i).toAlgHom) (deConciniKacSpecialization.E k C ζ j) =
        σ (braidE k ζ C i j) :=
      congrArg ρ ((specHom_braidE hg hC i j).trans (by rw [specHom_E]; rfl)).symm
    rw [h', hσF]
    by_cases hij : j = i
    · subst hij
      rw [braidE, if_pos rfl, map_neg, LinearMap.neg_apply, map_mul, Module.End.mul_apply, hKF,
        map_smul, ← Module.End.mul_apply, ← map_mul, ← pow_succ', ← hσF, hn', smul_zero, neg_zero]
    · rw [braidE, if_neg hij, map_smul, LinearMap.smul_apply,
        stringE_apply_F_pow σ (Ne.symm hij) hg hE (hK _), smul_zero]
  · have h' : (ρ.comp (braidSpec hC hg i).toAlgHom) (deConciniKacSpecialization.K k C ζ μ) =
        σ (K k ζ _ (C.rootLatticeReflection i μ)) :=
      congrArg ρ ((specHom_K_rootLatticeReflection hg hC i μ).trans (by rw [specHom_K]; rfl)).symm
    rw [h', hσF, hKF, rootLattice_pairing_reflection_self, neg_neg, C.latticeForm_single_left,
      one_mul, ← rootLattice_pairing_eq, mul_comm, mul_comm (n : ℤ), zpow_mul, zpow_natCast,
      Units.val_pow_eq_pow_val]

omit [Fintype I] [DecidableEq I] in
/-- The vector `F_i ^ n v` is not zero for a highest weight vector `v` as long as no weight before
it stops the string and `n` is below the order of `ζ`. -/
theorem IsHighest.F_pow_apply_ne_zero (hg : IsGoodValue C ζ) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (h : IsHighest ρ P γ v χ) {i : I}
    {n : ℕ} (hn : n < l) (hχ : ∀ m < n, χ (single i 1) ^ 2 ≠ ((ζ ^ (2 * C.d i * m) : kˣ) : k)) :
    ρ (deConciniKacSpecialization.F k C ζ i ^ n) v ≠ 0 := by
  have e := Uq.F_pow_apply_ne_zero (ρ.comp (specHom hg)) h.ne_zero
    ((congrArg (fun x => ρ x v) (specHom_E hg i)).trans (h.E_apply i))
    ((congrArg (fun x => ρ x v) (specHom_K hg _)).trans (h.K_apply _))
    (fun m h₀ hm => pow_d_two_mul_ne_one hodd hd hζ i h₀ (hm.trans_lt hn)) hχ
  rwa [AlgHom.comp_apply, map_pow, specHom_F] at e

/-- **The extremal vector after a reflection**: a highest weight vector `v` of a graded simple
module becomes `F_i ^ n v` after the braid automorphism `T_i`, where `n` is the least length at
which the weight or the order of `ζ` stops the string of `v`. -/
theorem IsHighest.comp_braidSpec (hC : C.IsFiniteType) (hg : IsGoodValue C ζ) (hl : 1 < l)
    (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hw : Function.Injective w) (hP : IsDepthGrading ρ P w) (hs : IsGradedSimple ρ P)
    (h : IsHighest ρ P γ v χ) (i : I) {n : ℕ} (hn : n < l)
    (hχ : ∀ m < n, χ (single i 1) ^ 2 ≠ ((ζ ^ (2 * C.d i * m) : kˣ) : k))
    (hχ' : n + 1 = l ∨ χ (single i 1) ^ 2 = ((ζ ^ (2 * C.d i * n) : kˣ) : k)) :
    IsDepthGrading (ρ.comp (braidSpec hC hg i).toAlgHom) P (w.comp (C.rootLatticeReflection i)) ∧
      IsGradedSimple (ρ.comp (braidSpec hC hg i).toAlgHom) P ∧
      IsHighest (ρ.comp (braidSpec hC hg i).toAlgHom) P (γ + n • w (single i 1))
        (ρ (deConciniKacSpecialization.F k C ζ i ^ n) v)
        fun μ => χ (C.rootLatticeReflection i μ) *
          ((ζ ^ (n * C.latticeForm (single i 1) μ) : kˣ) : k) := by
  refine ⟨hP.comp_braidSpec hC hg i, hs.comp_braidSpec hC hg i, ?_⟩
  let σ : Uq k ζ (RootDatum.rootLattice C) →ₐ[k] Module.End k L := ρ.comp (specHom hg)
  have hσF (m : ℕ) : ρ (deConciniKacSpecialization.F k C ζ i ^ m) = σ (F k ζ _ i ^ m) :=
    congrArg ρ ((congrArg (· ^ m) (specHom_F hg i)).symm.trans (map_pow (specHom hg) _ m).symm)
  have hσE (j : I) : σ (E k ζ _ j) = ρ (deConciniKacSpecialization.E k C ζ j) :=
    congrArg ρ (specHom_E hg j)
  have hσK (μ : I →₀ ℤ) : σ (K k ζ _ μ) = ρ (deConciniKacSpecialization.K k C ζ μ) :=
    congrArg ρ (specHom_K hg μ)
  have hE (j : I) : σ (E k ζ _ j) v = 0 := hσE j ▸ h.E_apply j
  have hK (μ : I →₀ ℤ) : σ (K k ζ _ μ) v = χ μ • v := hσK μ ▸ h.K_apply μ
  have hstop : ρ (deConciniKacSpecialization.F k C ζ i ^ (n + 1)) v = 0 := by
    rcases hχ' with rfl | hχ'
    · rw [hs.apply_F_pow_eq_zero hC hg hl hodd hd hζ hw hP h.mem h.ne_zero, LinearMap.zero_apply]
    · refine hs.eq_zero_of_E_apply hg hw hP h.mem h.ne_zero (hP.F_pow_mem i _ h.mem)
        (fun j => ?_) fun μ => ⟨_, by
          rw [hσF, ← hσK, ← Module.End.mul_apply, ← map_mul, K_mul_F_pow, map_smul,
            LinearMap.smul_apply, map_mul, Module.End.mul_apply, hK, map_smul, smul_smul]⟩
      rw [← hσE, hσF]
      by_cases hij : j = i
      · subst hij
        have h' := E_apply_F_pow σ (hE j) (hK _) n
        have hc : ((ζ ^ C.d j : kˣ) : k)⁻¹ ^ n * χ (single j 1) -
            ((ζ ^ C.d j : kˣ) : k) ^ n * (χ (single j 1))⁻¹ = 0 := by
          rw [mul_comm 2, mul_assoc, pow_mul, mul_comm 2, pow_mul, Units.val_pow_eq_pow_val,
            Units.val_pow_eq_pow_val] at hχ'
          have h₀ : χ (single j 1) ≠ 0 := fun h₀ => by
            rw [h₀, zero_pow two_ne_zero] at hχ'
            exact pow_ne_zero 2 (pow_ne_zero n (Units.ne_zero _)) hχ'.symm
          rw [inv_pow, sub_eq_zero]
          field_simp
          exact hχ'
        rw [hc, mul_zero, zero_smul] at h'
        refine (smul_eq_zero.1 h').resolve_left (pow_ne_zero 2 ?_)
        rw [← Units.val_inv_eq_inv_val]
        exact hg.sub_inv_ne_zero j
      · have h' : E k ζ (RootDatum.rootLattice C) j * F k ζ _ i ^ (n + 1) =
            F k ζ _ i ^ (n + 1) * E k ζ _ j := Commute.pow_right (E_mul_F_comm hij) _
        rw [← Module.End.mul_apply, ← map_mul, h', map_mul, Module.End.mul_apply, hE, map_zero]
  have h' := h.comp_braidSpec_of_F_pow hC hg (h.F_pow_apply_ne_zero hg hodd hd hζ hn hχ) hstop
  exact ⟨hP.F_pow_mem i n h.mem, h'.ne_zero, h'.E_apply, h'.K_apply⟩

end Uq

end QuantumGroup

end
