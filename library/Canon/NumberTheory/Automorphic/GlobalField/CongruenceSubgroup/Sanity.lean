import Canon.NumberTheory.Automorphic.GlobalField.CongruenceSubgroup
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.Padics.PadicIntegers

open scoped RestrictedProduct MatrixGroups

noncomputable section

namespace CongruenceSubgroupSanity

open Matrix Matrix.GeneralLinearGroup

lemma intCast_eq_zero_iff_mem_span (N : ℕ) (a : ℤ) :
    (a : ZMod N) = 0 ↔ a ∈ Ideal.span {(N : ℤ)} := by
  rw [Ideal.mem_span_singleton, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma intCast_eq_one_iff_mem_span (N : ℕ) (a : ℤ) :
    (a : ZMod N) = 1 ↔ a - 1 ∈ Ideal.span {(N : ℤ)} := by
  rw [← intCast_eq_zero_iff_mem_span, Int.cast_sub, Int.cast_one, sub_eq_zero]

lemma toGL_inv_coe (γ : SL(2, ℤ)) :
    (((SpecialLinearGroup.toGL γ)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      adjugate (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [← map_inv]
  exact SpecialLinearGroup.coe_inv γ

/-- Agreement: `γ ∈ SL(2, ℤ)` lies in `Γ₀((N))` iff it lies in Mathlib's `Γ₀(N)` (`c ≡ 0`).
Catalogue: nt-def-principal-congruence-subgroup-4. -/
theorem toGL_mem_Gamma0_iff (N : ℕ) (γ : SL(2, ℤ)) :
    SpecialLinearGroup.toGL γ ∈ Matrix.GeneralLinearGroup.Gamma0 (Ideal.span {(N : ℤ)}) ↔
      γ ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.Gamma0_mem, intCast_eq_zero_iff_mem_span,
    Matrix.GeneralLinearGroup.Gamma0, Submonoid.mem_units_iff, toGL_inv_coe, adjugate_fin_two]
  exact ⟨fun h => h.1, fun h => ⟨h, neg_mem h⟩⟩

/-- Agreement: `γ ∈ SL(2, ℤ)` lies in `Γ₁((N))` iff it lies in Mathlib's `Γ₁(N)`
(`a ≡ d ≡ 1`, `c ≡ 0`).
Catalogue: nt-def-principal-congruence-subgroup-4. -/
theorem toGL_mem_Gamma1_iff (N : ℕ) (γ : SL(2, ℤ)) :
    SpecialLinearGroup.toGL γ ∈ Matrix.GeneralLinearGroup.Gamma1 (Ideal.span {(N : ℤ)}) ↔
      γ ∈ CongruenceSubgroup.Gamma1 N := by
  rw [CongruenceSubgroup.Gamma1_mem, intCast_eq_one_iff_mem_span, intCast_eq_one_iff_mem_span,
    intCast_eq_zero_iff_mem_span, Matrix.GeneralLinearGroup.Gamma1, Submonoid.mem_units_iff,
    toGL_inv_coe, adjugate_fin_two]
  exact ⟨fun h => ⟨h.1.2.1, h.1.2.2, h.1.1⟩,
    fun h => ⟨⟨h.2.2, h.1, h.2.1⟩, neg_mem h.2.2, h.2.1, h.1⟩⟩

section Local

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] {C : V → Type*}
  [∀ v, SetLike (C v) (K v)] [∀ v, SubringClass (C v) (K v)] (O : ∀ v, C v)
  [∀ v, IsLocalRing (O v)]

lemma Gamma0_top {R : Type*} [CommRing R] : Matrix.GeneralLinearGroup.Gamma0 (⊤ : Ideal R) = ⊤ :=
  eq_top_iff.2 fun g _ => by
    rw [Matrix.GeneralLinearGroup.Gamma0, Submonoid.mem_units_iff]
    exact ⟨trivial, trivial⟩

lemma Gamma1_top {R : Type*} [CommRing R] : Matrix.GeneralLinearGroup.Gamma1 (⊤ : Ideal R) = ⊤ :=
  eq_top_iff.2 fun g _ => by
    rw [Matrix.GeneralLinearGroup.Gamma1, Submonoid.mem_units_iff]
    exact ⟨⟨trivial, trivial, trivial⟩, trivial, trivial, trivial⟩

/-- Degenerate `m_p = 0`: `K_p^D = K_p = GL(2, O_p)` (the image of `GL(2, O_p) → GL(2, F_p)`).
Catalogue: nt-def-principal-congruence-subgroup-4. -/
theorem localGamma0_zero (v : V) :
    RestrictedProduct.localGamma0 K O v 0 =
      (Matrix.GeneralLinearGroup.map (SubringClass.subtype (O v))).range := by
  rw [RestrictedProduct.localGamma0, pow_zero, Ideal.one_eq_top, Gamma0_top,
    MonoidHom.range_eq_map]

/-- Degenerate `m_p = 0`: `K̂_p^D = K_p = GL(2, O_p)` as well.
Catalogue: nt-def-principal-congruence-subgroup-4. -/
theorem localGamma1_zero (v : V) :
    RestrictedProduct.localGamma1 K O v 0 =
      (Matrix.GeneralLinearGroup.map (SubringClass.subtype (O v))).range := by
  rw [RestrictedProduct.localGamma1, pow_zero, Ideal.one_eq_top, Gamma1_top,
    MonoidHom.range_eq_map]

end Local

/-- `ℤ_3` is local (as the subring `PadicInt.subring 3` of `ℚ_3`). -/
instance : IsLocalRing (PadicInt.subring 3) := inferInstanceAs (IsLocalRing ℤ_[3])

/-- An integer prime to `3` is a unit of `ℤ_3`. -/
lemma isUnit_intCast_padicInt {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k) : IsUnit (k : ℤ_[3]) :=
  PadicInt.isUnit_iff.2 <| le_antisymm (PadicInt.norm_le_one _) <| not_lt.1 fun h =>
    hk (by exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd k).1 h)

lemma norm_three : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by
  exact_mod_cast Padic.norm_p (p := 3)

/-- Non-instance: `(1 1/3; 0 1) ∉ K_3^D` for every level: its entries are not in `ℤ_3`.
Catalogue: nt-def-principal-congruence-subgroup-4. -/
theorem upperRightHom_inv_three_not_mem_localGamma0 (m : ℕ) :
    upperRightHom (3⁻¹ : ℚ_[3]) ∉
      RestrictedProduct.localGamma0 (fun _ : Unit => ℚ_[3]) (fun _ => PadicInt.subring 3) () m := by
  rintro ⟨k, -, hk⟩
  have h : ((k 0 1 : PadicInt.subring 3) : ℚ_[3]) = 3⁻¹ :=
    congrArg (fun g : GL (Fin 2) ℚ_[3] => (g : Matrix (Fin 2) (Fin 2) ℚ_[3]) 0 1) hk
  have h1 := (k 0 1).2
  rw [h, PadicInt.mem_subring_iff, norm_inv, norm_three, inv_inv] at h1
  norm_num at h1

/-- `-1 ∈ K_3^D` at `m = 1`: `c = 0`.
Catalogue: nt-def-principal-congruence-subgroup-4. -/
theorem neg_one_mem_localGamma0 :
    Matrix.GeneralLinearGroup.map (SubringClass.subtype (PadicInt.subring 3))
      (-1 : GL (Fin 2) (PadicInt.subring 3)) ∈
      RestrictedProduct.localGamma0 (fun _ : Unit => ℚ_[3]) (fun _ => PadicInt.subring 3) () 1 := by
  refine ⟨-1, ?_, rfl⟩
  rw [Matrix.GeneralLinearGroup.Gamma0, SetLike.mem_coe, Submonoid.mem_units_iff]
  refine ⟨?_, ?_⟩ <;>
    simp [Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq]

/-- Non-instance: `-1 ∉ K̂_3^D` at `m = 1`: `a - 1 = -2` is a unit, so `a ≢ 1 mod 3`.
Catalogue: nt-def-principal-congruence-subgroup-4. -/
theorem neg_one_not_mem_localGamma1 :
    Matrix.GeneralLinearGroup.map (SubringClass.subtype (PadicInt.subring 3))
      (-1 : GL (Fin 2) (PadicInt.subring 3)) ∉
      RestrictedProduct.localGamma1 (fun _ : Unit => ℚ_[3]) (fun _ => PadicInt.subring 3) () 1 := by
  rintro ⟨k, hk, hkg⟩
  have h : k 0 0 = (-1 : GL (Fin 2) (PadicInt.subring 3)) 0 0 := Subtype.coe_injective
    (congrArg (fun g : GL (Fin 2) ℚ_[3] => (g : Matrix (Fin 2) (Fin 2) ℚ_[3]) 0 0) hkg)
  have hk' : k ∈ Matrix.GeneralLinearGroup.Gamma1 _ := hk
  rw [Matrix.GeneralLinearGroup.Gamma1, Submonoid.mem_units_iff] at hk'
  have h2 : (k : Matrix (Fin 2) (Fin 2) (PadicInt.subring 3)) 0 0 - 1 ∈
      IsLocalRing.maximalIdeal (PadicInt.subring 3) := by
    simpa only [pow_one] using hk'.1.2.1
  have e1 : ((-1 : GL (Fin 2) (PadicInt.subring 3)) :
      Matrix (Fin 2) (Fin 2) (PadicInt.subring 3)) 0 0 = -1 := by
    rw [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq]
  have e : (-1 - 1 : PadicInt.subring 3) = ((-2 : ℤ) : PadicInt.subring 3) := by
    push_cast
    ring
  rw [h, e1, e] at h2
  exact (IsLocalRing.mem_maximalIdeal _).1 h2 (isUnit_intCast_padicInt (by decide))

section Global

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] {C : V → Type*}
  [∀ v, SetLike (C v) (K v)] [∀ v, SubringClass (C v) (K v)] (O : ∀ v, C v)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma ext_of_eval {g h : GL ι (Πʳ v, [K v, O v])}
    (H : ∀ v, Matrix.GeneralLinearGroup.map (RestrictedProduct.evalRingHom K v) g =
      Matrix.GeneralLinearGroup.map (RestrictedProduct.evalRingHom K v) h) : g = h :=
  Matrix.GeneralLinearGroup.ext fun i j => Subtype.ext <| funext fun v =>
    congrArg (fun x : GL ι (K v) => (x : Matrix ι ι (K v)) i j) (H v)

open Classical in
/-- Characterisation: `(g_S)_v = g_v` for `v ∈ S` and `(g_S)_v = 1` for `v ∉ S`.
Catalogue: nt-con-decomposition-of-an-adelic-point-of-gl-2-relative-to-a-finit. -/
theorem map_glRestrict (T : Set V) (g : GL ι (Πʳ v, [K v, O v])) (v : V) :
    Matrix.GeneralLinearGroup.map (RestrictedProduct.evalRingHom K v)
        (RestrictedProduct.glRestrict K O T g) =
      if v ∈ T then Matrix.GeneralLinearGroup.map (RestrictedProduct.evalRingHom K v) g else 1 := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  have he : (RestrictedProduct.indicatorAdele K O T) v = if v ∈ T then 1 else 0 := rfl
  change RestrictedProduct.evalRingHom K v
      ((RestrictedProduct.indicatorAdele K O T • (g : Matrix ι ι (Πʳ v, [K v, O v])) +
        (1 - RestrictedProduct.indicatorAdele K O T) • (1 : Matrix ι ι (Πʳ v, [K v, O v]))) i j) = _
  by_cases hv : v ∈ T
  · simp [he, hv]
  · by_cases hij : i = j
    · simp [he, hv, hij, RestrictedProduct.one_apply]
    · simp [he, hv, one_apply_ne hij]

open Classical in
/-- `g_S ∈ G_S`: the `S`-part is `1` off `S`.
Catalogue: nt-con-decomposition-of-an-adelic-point-of-gl-2-relative-to-a-finit. -/
theorem glRestrict_mem_glSupportedIn (T : Set V) (g : GL ι (Πʳ v, [K v, O v])) :
    RestrictedProduct.glRestrict K O T g ∈ RestrictedProduct.glSupportedIn K O T :=
  Subgroup.mem_iInf.2 fun v => Subgroup.mem_iInf.2 fun hv =>
    (MonoidHom.mem_ker).2 <| by rw [map_glRestrict, if_neg hv]

open Classical in
/-- `g = g_S · ĝ_S`.
Catalogue: nt-con-decomposition-of-an-adelic-point-of-gl-2-relative-to-a-finit. -/
theorem glRestrict_mul_glRestrict_compl (T : Set V) (g : GL ι (Πʳ v, [K v, O v])) :
    RestrictedProduct.glRestrict K O T g * RestrictedProduct.glRestrict K O Tᶜ g = g :=
  ext_of_eval K O fun v => by
    rw [map_mul, map_glRestrict, map_glRestrict]
    by_cases hv : v ∈ T
    · rw [if_pos hv, if_neg (fun h => h hv), mul_one]
    · rw [if_neg hv, if_pos (show v ∈ Tᶜ from hv), one_mul]

/-- Degenerate: `G_V = G_A` (no condition when `S` is every place).
Catalogue: nt-con-decomposition-of-an-adelic-point-of-gl-2-relative-to-a-finit. -/
theorem glSupportedIn_univ : RestrictedProduct.glSupportedIn (ι := ι) K O Set.univ = ⊤ :=
  eq_top_iff.2 fun _ _ => Subgroup.mem_iInf.2 fun v => Subgroup.mem_iInf.2 fun h =>
    absurd (Set.mem_univ v) h

lemma eq_one_of_mem_glSupportedIn_empty {g : GL ι (Πʳ v, [K v, O v])}
    (hg : g ∈ RestrictedProduct.glSupportedIn K O ∅) : g = 1 :=
  ext_of_eval K O fun v => by
    rw [map_one]
    exact (MonoidHom.mem_ker).1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hg v)
      (Set.notMem_empty v))

variable [∀ v, IsLocalRing (O v)]

/-- Degenerate: `G_∅^D = G_A`.
Catalogue: nt-def-the-open-subgroup-g-s-d-of-ga. -/
theorem congruenceGamma0_empty (D : V →₀ ℕ) : RestrictedProduct.congruenceGamma0 K O D ∅ = ⊤ :=
  eq_top_iff.2 fun _ _ => Subgroup.mem_iInf.2 fun v => Subgroup.mem_iInf.2 fun h =>
    absurd h (Set.notMem_empty v)

/-- `Ĝ_S ⊆ G_S^D`: the congruence condition is imposed at the places of `S` only.
Catalogue: nt-def-the-open-subgroup-g-s-d-of-ga. -/
theorem glSupportedIn_compl_le_congruenceGamma0 (D : V →₀ ℕ) (T : Set V) :
    RestrictedProduct.glSupportedIn K O Tᶜ ≤ RestrictedProduct.congruenceGamma0 K O D T :=
  fun g hg => Subgroup.mem_iInf.2 fun v => Subgroup.mem_iInf.2 fun hv => by
    rw [Subgroup.mem_comap,
      (MonoidHom.mem_ker).1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hg v) (fun h => h hv))]
    exact one_mem _

open Classical in
/-- Characterisation `G_S^D = K_S^D · Ĝ_S`: `g ∈ G_S^D` iff `g_S ∈ K_S^D`.
Catalogue: nt-def-the-open-subgroup-g-s-d-of-ga. -/
theorem mem_congruenceGamma0_iff_glRestrict_mem_productGamma0 (D : V →₀ ℕ) (T : Set V)
    (g : GL (Fin 2) (Πʳ v, [K v, O v])) :
    g ∈ RestrictedProduct.congruenceGamma0 K O D T ↔
      RestrictedProduct.glRestrict K O T g ∈ RestrictedProduct.productGamma0 K O D T := by
  rw [RestrictedProduct.productGamma0, Subgroup.mem_inf,
    and_iff_right (glRestrict_mem_glSupportedIn K O T g), RestrictedProduct.congruenceGamma0,
    Subgroup.mem_iInf, Subgroup.mem_iInf]
  refine forall_congr' fun v => ?_
  rw [Subgroup.mem_iInf, Subgroup.mem_iInf]
  refine forall_congr' fun hv => ?_
  rw [Subgroup.mem_comap, Subgroup.mem_comap, map_glRestrict, if_pos hv]

/-- `K̂_S^D ⊆ K_S^D`.
Catalogue: nt-def-global-at-s-congruence-subgroups-k-s-d-and-k-s-d. -/
theorem productGamma1_le_productGamma0 (D : V →₀ ℕ) (T : Set V) :
    RestrictedProduct.productGamma1 K O D T ≤ RestrictedProduct.productGamma0 K O D T := by
  have h : ∀ v m, RestrictedProduct.localGamma1 K O v m ≤ RestrictedProduct.localGamma0 K O v m :=
    fun v m => Subgroup.map_mono fun g hg => by
      rw [Matrix.GeneralLinearGroup.Gamma1, Submonoid.mem_units_iff] at hg
      rw [Matrix.GeneralLinearGroup.Gamma0, Submonoid.mem_units_iff]
      exact ⟨hg.1.1, hg.2.1⟩
  rw [RestrictedProduct.productGamma0, RestrictedProduct.productGamma1,
    RestrictedProduct.congruenceGamma0]
  exact inf_le_inf_left _ (iInf₂_mono fun v _ => Subgroup.comap_mono (h v (D v)))

/-- Degenerate: `K_∅^D = 1`.
Catalogue: nt-def-global-at-s-congruence-subgroups-k-s-d-and-k-s-d. -/
theorem productGamma0_empty (D : V →₀ ℕ) : RestrictedProduct.productGamma0 K O D ∅ = ⊥ :=
  eq_bot_iff.2 fun _ hg =>
    Subgroup.mem_bot.2 (eq_one_of_mem_glSupportedIn_empty K O (Subgroup.mem_inf.1 hg).1)

/-- Degenerate: `K̂_∅^D = 1`.
Catalogue: nt-def-global-at-s-congruence-subgroups-k-s-d-and-k-s-d. -/
theorem productGamma1_empty (D : V →₀ ℕ) : RestrictedProduct.productGamma1 K O D ∅ = ⊥ :=
  eq_bot_iff.2 fun _ hg =>
    Subgroup.mem_bot.2 (eq_one_of_mem_glSupportedIn_empty K O (Subgroup.mem_inf.1 hg).1)

/-- Degenerate `D = 0`: `K_S^0 = K̂_S^0` (both `∏_{p ∈ S} GL(2, O_p)`).
Catalogue: nt-def-global-at-s-congruence-subgroups-k-s-d-and-k-s-d. -/
theorem productGamma0_zero (T : Set V) :
    RestrictedProduct.productGamma0 K O 0 T = RestrictedProduct.productGamma1 K O 0 T := by
  rw [RestrictedProduct.productGamma0, RestrictedProduct.productGamma1,
    RestrictedProduct.congruenceGamma0]
  simp only [Finsupp.coe_zero, Pi.zero_apply, localGamma0_zero, localGamma1_zero]

end Global

/-- Non-instance: one place `()` with `K = ℚ_3`, `O = ℤ_3`, `S = {()}`: `(1 x; 0 1)` for the adèle
`x = 1/3` is not in `G_S^D` for any `D`, since its component at `()` is not in `K_3^D`.
Catalogue: nt-def-the-open-subgroup-g-s-d-of-ga. -/
theorem upperRightHom_inv_three_not_mem_congruenceGamma0 (D : Unit →₀ ℕ) :
    upperRightHom (RestrictedProduct.mk (fun _ => 3⁻¹)
        (Filter.eventually_cofinite.2 (Set.toFinite _)) :
        Πʳ _ : Unit, [ℚ_[3], PadicInt.subring 3]) ∉
      RestrictedProduct.congruenceGamma0 (fun _ : Unit => ℚ_[3]) (fun _ => PadicInt.subring 3)
        D {()} := by
  intro h
  refine upperRightHom_inv_three_not_mem_localGamma0 (D ()) ?_
  convert Subgroup.mem_comap.1
    (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 h ()) (Set.mem_singleton ())) using 2
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

section Siegel

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] {C : V → Type*}
  [∀ v, SetLike (C v) (K v)] [∀ v, SubringClass (C v) (K v)] (O : ∀ v, C v)
  (v : V) (absv : AbsoluteValue (K v) ℝ) (Kloc : ∀ w, Subgroup (GL (Fin 2) (K w)))

/-- Degenerate: `ω₁ = ∅` gives the empty Siegel domain.
Catalogue: nt-def-siegel-domain. -/
theorem siegelSet_empty_left (ω₂ : Set (Πʳ w, [K w, O w])ˣ) (c : ℝ) :
    RestrictedProduct.siegelSet K O v absv Kloc ∅ ω₂ c = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, hx, _⟩ => hx

/-- `1 ∈ S(ω₁, ω₂, c, v)` when `0 ∈ ω₁`, `1 ∈ ω₂` and `c ≤ 1` (`|b₁|_v ≥ c` is not strict).
Catalogue: nt-def-siegel-domain. -/
theorem one_mem_siegelSet (ω₁ : Set (Πʳ w, [K w, O w])) (ω₂ : Set (Πʳ w, [K w, O w])ˣ) {c : ℝ}
    (h₀ : 0 ∈ ω₁) (h₁ : 1 ∈ ω₂) (hc : c ≤ 1) :
    1 ∈ RestrictedProduct.siegelSet K O v absv Kloc ω₁ ω₂ c := by
  have hd : Matrix.diagonal ![(1 : Πʳ w, [K w, O w]), 1] = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> rfl
  refine ⟨0, h₀, 1, 1, h₁, 1, one_mem _, ?_, 1, fun w => by rw [map_one]; exact one_mem _, ?_⟩
  · change c ≤ absv 1
    rw [absv.map_one]
    exact hc
  · simp only [AddChar.map_zero_eq_one, mul_one, Units.val_one, map_one, hd]

/-- Right `K`-invariance: `S(ω₁, ω₂, c, v) K = S(ω₁, ω₂, c, v)`.
Catalogue: nt-def-siegel-domain. -/
theorem mul_mem_siegelSet {ω₁ : Set (Πʳ w, [K w, O w])} {ω₂ : Set (Πʳ w, [K w, O w])ˣ} {c : ℝ}
    {g k' : GL (Fin 2) (Πʳ w, [K w, O w])}
    (hg : g ∈ RestrictedProduct.siegelSet K O v absv Kloc ω₁ ω₂ c)
    (hk' : ∀ w, Matrix.GeneralLinearGroup.map (RestrictedProduct.evalRingHom K w) k' ∈ Kloc w) :
    g * k' ∈ RestrictedProduct.siegelSet K O v absv Kloc ω₁ ω₂ c := by
  obtain ⟨x, hx, a, b, hb, t, ht, hc, k, hk, hgk⟩ := hg
  refine ⟨x, hx, a, b, hb, t, ht, hc, k * k', fun w => ?_, ?_⟩
  · rw [map_mul]
    exact mul_mem (hk w) (hk' w)
  · rw [Units.val_mul g k', hgk, Units.val_mul k k', Matrix.mul_assoc]

end Siegel

end CongruenceSubgroupSanity
