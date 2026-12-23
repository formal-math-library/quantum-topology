/-
The l-centre is closed under the bracket.
-/
import Canon.Lemmas.QuantumGroup.DCK.BracketCenter
import Canon.Lemmas.QuantumGroup.DCK.BracketNeg
import Canon.Lemmas.QuantumGroup.DCK.BracketRankOne
import Canon.Lemmas.QuantumGroup.DCK.LCenterBasis

/-!
# `Z₀` is closed under the bracket

The derivation of `E_i ^ l` maps the generators of `Z₀` of a longest word that starts with `i`
into `Z₀`; the Chevalley involution gives the same for `F_i ^ l`, and the braid automorphisms
carry this to every root vector.

## Main results

* `Uq.centreBracket_E_pow_mem_lCenter`: `{E_i ^ l, Z₀} ⊆ Z₀`.
* `Uq.map_chevalleySpec_lCenter`: the Chevalley involution maps `Z₀` onto itself.
* `Uq.centreBracket_mem_lCenter`: `{Z₀, Z₀} ⊆ Z₀`.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] [CharZero k]
  {C : CartanDatum I}
  {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
  (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)

omit [Fintype I] [DecidableEq I] [CharZero k] in
/-- The Chevalley involution commutes with the bracket. -/
theorem chevalleySpec_centreBracket {a b : deConciniKacSpecialization k C ζ}
    (ha : a ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (hb : b ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    chevalleySpec k C ζ (centreBracket a b) =
      centreBracket (chevalleySpec k C ζ a) (chevalleySpec k C ζ b) := by
  obtain ⟨x, rfl⟩ := dckLocalMk_surjective a
  obtain ⟨y, hy⟩ : ∃ y : dckLocalForm k C ζ,
      (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        chevalleyHom (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) x :=
    ⟨⟨_, chevalleyHom_mem_dckLocalForm _ x.2⟩, rfl⟩
  have e : chevalleySpec k C ζ (dckLocalMk k C ζ x) = dckLocalMk k C ζ y :=
    (chevalleySpec_mk x).trans (congrArg _ (Subtype.ext hy.symm))
  have hy' : dckLocalMk k C ζ y ∈
      Subalgebra.center k (deConciniKacSpecialization k C ζ) :=
    e ▸ chevalleySpec_mem_center ha
  rw [centreBracket_eq_dckAd ha hb, e, centreBracket_eq_dckAd hy' (chevalleySpec_mem_center hb),
    chevalleySpec_dckAd ha hy hy' b]

include hC in
omit [CharZero k] in
/-- The braid automorphisms commute with the bracket. -/
theorem braidSpec_centreBracket (hgood : IsGoodValue C ζ) (i : I)
    {a b : deConciniKacSpecialization k C ζ}
    (ha : a ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (hb : b ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    braidSpec hC hgood i (centreBracket a b) =
      centreBracket (braidSpec hC hgood i a) (braidSpec hC hgood i b) := by
  have hT : ∀ c, c ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ) →
      braidSpec hC hgood i c ∈
        Subalgebra.center k (deConciniKacSpecialization k C ζ) :=
    fun c hc => by
      rw [Subalgebra.mem_center_iff] at hc ⊢
      intro y
      rw [← (braidSpec hC hgood i).apply_symm_apply y, ← map_mul, ← map_mul, hc]
  have ha' := hT a ha
  have hb' := hT b hb
  obtain ⟨x, rfl⟩ := dckLocalMk_surjective a
  obtain ⟨y, rfl⟩ := dckLocalMk_surjective b
  rw [braidSpec_mk] at ha' hb'
  obtain ⟨z, hz, e⟩ := exists_dckPoisson (x := x) (y := y) (Subalgebra.mem_center_iff.1 ha _).symm
  rw [centreBracket_mk ha hb, e, braidSpec_mk, braidSpec_mk, braidSpec_mk,
    centreBracket_mk ha' hb']
  refine (dckPoisson_eq ?_).symm
  show _ * _ - _ * _ = paramSub ζ • (braid (RatFunc k) (genericParameter k) hC
    genericParameter_not_root i).toAlgHom z
  rw [← map_mul, ← map_mul, ← map_sub, hz, map_smul]

include hC hl hodd hd hζ

omit [CharZero k] in
/-- The powers `E_i ^ l` and `F_i ^ l` and the `K_(lν)` lie in `Z₀` of every longest word. -/
theorem generator_pow_mem_lCenter {w : List I} (hw : C.IsLongestWord w) (i : I) :
    deConciniKacSpecialization.E k C ζ i ^ l ∈
        deConciniKacSpecialization.lCenter k C ζ w l ∧
      deConciniKacSpecialization.F k C ζ i ^ l ∈
        deConciniKacSpecialization.lCenter k C ζ w l := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  obtain ⟨u, hiu⟩ := CartanDatum.IsLongestWord.exists_isLongestWord_cons C hw i
  obtain ⟨h1, h2⟩ := rootVector_pow_mem_lCenter hC hl hodd hd hζ hiu.1 hw ⟨0, Nat.succ_pos _⟩
  rw [(specRootVector_eq_foldr hgood hC _ _).1] at h1
  rw [(specRootVector_eq_foldr hgood hC _ _).2] at h2
  exact ⟨h1, h2⟩

omit [CharZero k] in
/-- Two torus elements have bracket zero. -/
theorem centreBracket_K_K (μ ν : I →₀ ℤ) :
    centreBracket (deConciniKacSpecialization.K k C ζ ((l : ℤ) • μ))
      (deConciniKacSpecialization.K k C ζ ((l : ℤ) • ν)) = 0 := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  obtain ⟨w, hw⟩ := C.exists_isLongestWord_iff.2 hC
  have hcen : ∀ ρ : I →₀ ℤ, dckLocalMk k C ζ (localK C ζ ((l : ℤ) • ρ)) ∈
      Subalgebra.center k (deConciniKacSpecialization k C ζ) := fun ρ => by
    rw [dckLocalMk_localK]
    exact lCenter_le_center hC hl hodd hd hζ w (K_smul_mem_lCenter hgood w ρ)
  rw [← dckLocalMk_localK, ← dckLocalMk_localK, centreBracket_mk (hcen μ) (hcen ν)]
  refine (dckPoisson_eq (z := 0) ?_).trans (map_zero _)
  rw [coe_localK, coe_localK, K_mul_K, K_mul_K, add_comm, sub_self, ZeroMemClass.coe_zero,
    smul_zero]

omit [CharZero k] in
/-- **The Chevalley involution maps `Z₀` into itself.** -/
theorem map_chevalleySpec_lCenter {w : List I}
    {b : deConciniKacSpecialization k C ζ}
    (hb : b ∈ deConciniKacSpecialization.lCenter k C ζ w l) :
    chevalleySpec k C ζ b ∈ deConciniKacSpecialization.lCenter k C ζ w l := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  suffices h : (deConciniKacSpecialization.lCenter k C ζ w l).map (chevalleySpec k C ζ) ≤
      deConciniKacSpecialization.lCenter k C ζ w l from h ⟨b, hb, rfl⟩
  conv_lhs => rw [deConciniKacSpecialization.lCenter, AlgHom.map_adjoin]
  refine Algebra.adjoin_le ?_
  have hK : ∀ ν : I →₀ ℤ, chevalleySpec k C ζ
      (deConciniKacSpecialization.K k C ζ ((l : ℤ) • ν)) ∈
      deConciniKacSpecialization.lCenter k C ζ w l := fun ν => by
    rw [chevalleySpec_K, ← smul_neg]
    exact K_smul_mem_lCenter hgood w (-ν)
  rintro _ ⟨_, (((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩), rfl⟩
  all_goals dsimp only [SetLike.mem_coe]
  · obtain ⟨c, hc, e⟩ := exists_negRootVector_eq_smul hC hgood w r
    have h1 : chevalleySpec k C ζ (deConciniKacSpecialization.posRootVector k C ζ w r) ^ l =
        (c ^ l)⁻¹ • deConciniKacSpecialization.negRootVector k C ζ w r ^ l := by
      rw [e, smul_pow, inv_smul_smul₀ (pow_ne_zero l hc)]
    rw [map_pow, h1]
    exact Subalgebra.smul_mem _ (rootVector_pow_mem_lCenter_self w r).2 _
  · obtain ⟨c, hc, e⟩ := exists_negRootVector_eq_smul hC hgood w r
    rw [map_pow, e, map_smul, ← AlgHom.comp_apply, chevalleySpec_comp_self, AlgHom.id_apply,
      smul_pow]
    exact Subalgebra.smul_mem _ (rootVector_pow_mem_lCenter_self w r).1 _
  · have := hK (single j 1)
    rwa [smul_single, smul_eq_mul, mul_one] at this
  · have := hK (single j (-1))
    rwa [smul_single, smul_eq_mul, mul_neg, mul_one] at this

/-- **`{E_i ^ l, Z₀} ⊆ Z₀`.** -/
theorem centreBracket_E_pow_mem_lCenter {w : List I} (hw : C.IsLongestWord w) (i : I)
    {b : deConciniKacSpecialization k C ζ}
    (hb : b ∈ deConciniKacSpecialization.lCenter k C ζ w l) :
    centreBracket (deConciniKacSpecialization.E k C ζ i ^ l) b ∈
      deConciniKacSpecialization.lCenter k C ζ w l := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  obtain ⟨u, hiu⟩ := CartanDatum.IsLongestWord.exists_isLongestWord_cons C hw i
  obtain ⟨j, hv, hj⟩ := CartanDatum.IsLongestWord.exists_isLongestWord_concat C hiu
  set Z := deConciniKacSpecialization.lCenter k C ζ w l with hZ
  have hcen : ∀ z ∈ Z, z ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ) :=
    fun z hz => lCenter_le_center hC hl hodd hd hζ w hz
  have hposZ : ∀ z, z ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ) → z ∈ specPos k C ζ → z ∈ Z :=
    fun z h h' => Algebra.adjoin_mono (fun x hx => Or.inl (Or.inl (Or.inl hx)))
      (mem_adjoin_posRootVector_pow hC hl hodd hd hζ hw h h')
  have hnegZ : ∀ z, z ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ) → z ∈ specNeg k C ζ → z ∈ Z :=
    fun z h h' => Algebra.adjoin_mono (fun x hx => Or.inl (Or.inl (Or.inr hx)))
      (mem_adjoin_negRootVector_pow hC hl hodd hd hζ hw h h')
  obtain ⟨hEi, hFi⟩ := generator_pow_mem_lCenter hC hl hodd hd hζ hw i
  have hEc : dckLocalMk k C ζ (localE C ζ i ^ l) ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ) := by
    rw [map_pow, dckLocalMk_localE]; exact hcen _ hEi
  have hFc : dckLocalMk k C ζ (localF C ζ i ^ l) ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ) := by
    rw [map_pow, dckLocalMk_localF]; exact hcen _ hFi
  have hKc : ∀ ν : I →₀ ℤ, dckLocalMk k C ζ (localK C ζ ((l : ℤ) • ν)) ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ) := fun ν => by
    rw [dckLocalMk_localK]; exact hcen _ (K_smul_mem_lCenter hgood w ν)
  have hpair : ∀ (ν : I →₀ ℤ) (s : I),
      ζ ^ (RootDatum.rootLattice C).pairing s ((l : ℤ) • ν) = 1 := fun ν s => by
    rw [map_zsmul, smul_eq_mul, zpow_mul, zpow_natCast,
      (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one, one_zpow]
  rw [show deConciniKacSpecialization.E k C ζ i ^ l =
    dckLocalMk k C ζ (localE C ζ i ^ l) by rw [map_pow, dckLocalMk_localE]]
  rw [centreBracket_eq_dckAd hEc (hcen b hb)]
  have hgen : deConciniKacSpecialization.lCenter k C ζ (i :: u) l = Z :=
    lCenter_eq_of_isLongestWord hC hl hodd hd hζ hiu hw
  have hb' : b ∈ deConciniKacSpecialization.lCenter k C ζ (i :: u) l := by rw [hgen]; exact hb
  suffices hall : ∀ g ∈ deConciniKacSpecialization.lCenter k C ζ (i :: u) l,
      dckAd (localE C ζ i ^ l) hEc g ∈ deConciniKacSpecialization.lCenter k C ζ (i :: u) l by
    rw [← hgen]; exact hall b hb'
  intro g hg
  refine dckAd_mem_adjoin hEc (fun g hg => ?_) hg
  change _ ∈ deConciniKacSpecialization.lCenter k C ζ (i :: u) l
  rw [hgen]
  have hK : ∀ ν : I →₀ ℤ, dckAd (localE C ζ i ^ l) hEc
      (deConciniKacSpecialization.K k C ζ ((l : ℤ) • ν)) ∈ Z := fun ν => by
    rw [← dckLocalMk_localK, dckAd_mk, dckPoisson_E_pow_K i l _ (by
      rw [zpow_mul, zpow_natCast, (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one, one_zpow])]
    exact Z.smul_mem (mul_mem hEi (K_smul_mem_lCenter hgood w ν)) _
  rcases hg with ((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨s, rfl⟩) | ⟨s, rfl⟩
  · obtain ⟨hr, -⟩ := rootVector_pow_mem_lCenter hC hl hodd hd hζ hiu.1 hw r
    exact hposZ _ (dckAd_mem_center hEc (hcen _ hr)) (dckAd_mem_specPos hgood hEc
      (pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) l)
      (pow_mem (posRootVector_mem_adjoin_E hC hgood hiu.1 r) l))
  · change Fin (u.length + 1) at r
    cases r using Fin.cases with
    | zero =>
      show dckAd _ hEc (deConciniKacSpecialization.negRootVector k C ζ (i :: u) _ ^ l) ∈ Z
      rw [(specRootVector_eq_foldr hgood hC _ _).2]
      show dckAd _ hEc (deConciniKacSpecialization.F k C ζ i ^ l) ∈ Z
      obtain ⟨c, -, e⟩ := exists_dckPoisson_E_pow_F_pow hl hd hodd hζ hgood i
      rw [← dckLocalMk_localF, ← map_pow, dckAd_mk, e]
      refine Z.smul_mem (sub_mem ?_ ?_) c
      · have := K_smul_mem_lCenter (l := l) hgood w (single i 1)
        rwa [smul_single, smul_eq_mul, mul_one] at this
      · have := K_smul_mem_lCenter (l := l) hgood w (single i (-1))
        rwa [smul_single, smul_eq_mul, mul_neg, mul_one] at this
    | succ r =>
      show dckAd _ hEc (deConciniKacSpecialization.negRootVector k C ζ (i :: u) _ ^ l) ∈ Z
      set T := braidSpec hC hgood i with hT
      set y := deConciniKacSpecialization.negRootVector k C ζ (u ++ [j]) ⟨r, by simp⟩ ^ l with hy
      have hyT : T y = deConciniKacSpecialization.negRootVector k C ζ (i :: u) r.succ ^ l := by
        rw [hy, map_pow, (specRootVector_eq_foldr hgood hC _ _).2,
          (specRootVector_eq_foldr hgood hC _ _).2]
        simp [List.take_append_of_le_length r.2.le, List.getElem_append_left r.2]
        rfl
      have hyZ : y ∈ Z := (rootVector_pow_mem_lCenter hC hl hodd hd hζ hv.1 hw _).2
      have hyneg : y ∈ specNeg k C ζ := by
        obtain ⟨c, -, e⟩ := exists_negRootVector_eq_smul hC hgood (u ++ [j]) ⟨r, by simp⟩
        refine pow_mem ?_ l
        rw [e, ← map_specPos_chevalleySpec.1]
        exact Subalgebra.smul_mem _
          (Subalgebra.mem_map.2 ⟨_, posRootVector_mem_adjoin_E hC hgood hv.1 _, rfl⟩) _
      -- `E_i ^ l` is the image under `T` of a multiple of `K_(-l α_i) F_i ^ l`
      obtain ⟨hTE, hTF, hTK⟩ := braidSpec_self_values hC hgood i
      obtain ⟨a, ha⟩ : ∃ a : k, T (deConciniKacSpecialization.K k C ζ
          ((l : ℤ) • single i (-1)) *
          deConciniKacSpecialization.F k C ζ i ^ l) =
          a • deConciniKacSpecialization.E k C ζ i ^ l ∧ a ≠ 0 := by
        obtain ⟨q, hq⟩ : ∃ q : kˣ, deConciniKacSpecialization.E k C ζ i *
            deConciniKacSpecialization.K k C ζ (single i (-1)) = (q : k) •
            (deConciniKacSpecialization.K k C ζ (single i (-1)) *
              deConciniKacSpecialization.E k C ζ i) := by
          refine ⟨(ζ ^ (RootDatum.rootLattice C).pairing i (single i (-1)))⁻¹, ?_⟩
          rw [← specHom_K hgood, ← specHom_E hgood, ← map_mul, ← map_mul, K_mul_E, map_smul,
            smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        obtain ⟨c, hc, e⟩ := exists_mul_pow_eq_smul q.ne_zero hq l
        refine ⟨(-1) ^ l * c, ?_, mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc⟩
        have hsw : C.rootLatticeReflection i ((l : ℤ) • single i (-1)) = (l : ℤ) • single i 1 := by
          rw [map_zsmul, single_neg, map_neg, C.rootLatticeReflection_single_self, ← single_neg,
            neg_neg]
        have hKp : deConciniKacSpecialization.K k C ζ (single i (-1)) ^ l =
            deConciniKacSpecialization.K k C ζ
              ((l : ℤ) • single i (-1)) := by
          rw [← specHom_K hgood, ← map_pow, ← K_nsmul, specHom_K, natCast_zsmul]
        rw [map_mul, hTK, hsw, map_pow, hTF, ← neg_one_smul k, smul_pow, e, hKp, smul_smul,
          mul_smul_comm, ← mul_assoc, ← specHom_K hgood, ← specHom_K hgood, ← map_mul, K_mul_K,
          ← smul_add, single_neg, add_neg_cancel, smul_zero, K_zero, map_one, one_mul]
      obtain ⟨ha, ha0⟩ := ha
      have hEeq : dckLocalMk k C ζ (localE C ζ i ^ l) = T (a⁻¹ •
          (deConciniKacSpecialization.K k C ζ ((l : ℤ) • single i (-1)) *
            deConciniKacSpecialization.F k C ζ i ^ l)) := by
        rw [map_smul, ha, inv_smul_smul₀ ha0, map_pow, dckLocalMk_localE]
      rw [← hyT, ← centreBracket_eq_dckAd hEc (hcen _ (by rw [hyT]; exact
          (rootVector_pow_mem_lCenter hC hl hodd hd hζ hiu.1 hw _).2)), hEeq]
      have hKF : deConciniKacSpecialization.K k C ζ
          ((l : ℤ) • single i (-1)) * deConciniKacSpecialization.F k C ζ i ^ l
          ∈ Z := mul_mem (K_smul_mem_lCenter hgood w _) hFi
      have hmap : Z.map (braidSpec hC hgood i).toAlgHom = Z :=
        map_braidSpec_lCenter hC hl hodd hd hζ hgood hw i
      rw [hT, ← braidSpec_centreBracket hC hgood i (hcen _ (Z.smul_mem hKF _)) (hcen _ hyZ),
        ← hmap]
      refine Subalgebra.mem_map.2 ⟨_, ?_, rfl⟩
      rw [centreBracket_smul_left _ (hcen _ hKF) (hcen _ hyZ),
        centreBracket_mul_left (hcen _ (K_smul_mem_lCenter hgood w _)) (hcen _ hFi) (hcen _ hyZ)]
      refine Z.smul_mem (add_mem (mul_mem ?_ hFi) (mul_mem (K_smul_mem_lCenter hgood w _) ?_)) _
      · rw [← dckLocalMk_localK, centreBracket_eq_dckAd (hKc _) (hcen _ hyZ)]
        obtain ⟨c, hc, e⟩ := dckAd_K_mem ((l : ℤ) • single i (-1)) (hpair _) (hKc _) hyneg
        rw [e]
        refine mul_mem (K_smul_mem_lCenter hgood w _) (hnegZ c ?_ hc)
        have : c = deConciniKacSpecialization.K k C ζ
            ((l : ℤ) • single i 1) * dckAd (localK C ζ ((l : ℤ) • single i (-1))) (hKc _) y := by
          rw [e, ← mul_assoc, ← specHom_K hgood, ← specHom_K hgood, ← map_mul, K_mul_K, ← smul_add,
            single_neg, add_neg_cancel, smul_zero, K_zero, map_one, one_mul]
        rw [this]
        exact mul_mem (hcen _ (K_smul_mem_lCenter hgood w _))
          (dckAd_mem_center (hKc _) (hcen _ hyZ))
      · rw [show deConciniKacSpecialization.F k C ζ i ^ l =
          dckLocalMk k C ζ (localF C ζ i ^ l) by rw [map_pow, dckLocalMk_localF],
          centreBracket_eq_dckAd hFc (hcen _ hyZ)]
        exact hnegZ _ (dckAd_mem_center hFc (hcen _ hyZ))
          (dckAd_mem_specNeg hgood hFc (pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) l)
            hyneg)
  · have := hK (single s 1)
    rwa [smul_single, smul_eq_mul, mul_one] at this
  · have := hK (single s (-1))
    rwa [smul_single, smul_eq_mul, mul_neg, mul_one] at this

/-- **`Z₀` is closed under the bracket.** -/
theorem centreBracket_mem_lCenter {w : List I} (hw : C.IsLongestWord w)
    {a b : deConciniKacSpecialization k C ζ}
    (ha : a ∈ deConciniKacSpecialization.lCenter k C ζ w l)
    (hb : b ∈ deConciniKacSpecialization.lCenter k C ζ w l) :
    centreBracket a b ∈ deConciniKacSpecialization.lCenter k C ζ w l := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  set Z := deConciniKacSpecialization.lCenter k C ζ w l with hZ
  have hcen : ∀ z ∈ Z, z ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ) :=
    fun z hz => lCenter_le_center hC hl hodd hd hζ w hz
  let P : deConciniKacSpecialization k C ζ → Prop := fun x =>
    x ∈ Z ∧ ∀ c ∈ Z, centreBracket x c ∈ Z
  have hPT : ∀ (i : I) x, P x → P (braidSpec hC hgood i x) := by
    rintro i x ⟨hx, hx'⟩
    have hmap : Z.map (braidSpec hC hgood i).toAlgHom = Z :=
      map_braidSpec_lCenter hC hl hodd hd hζ hgood hw i
    refine ⟨hmap.le (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩), fun c hc => ?_⟩
    obtain ⟨c', hc', rfl⟩ := Subalgebra.mem_map.1 (hmap.ge hc)
    rw [← hmap]
    exact Subalgebra.mem_map.2 ⟨_, hx' c' hc',
      braidSpec_centreBracket hC hgood i (hcen _ hx) (hcen _ hc')⟩
  have hPE : ∀ s, P (deConciniKacSpecialization.E k C ζ s ^ l) := fun s =>
    ⟨(generator_pow_mem_lCenter hC hl hodd hd hζ hw s).1,
      fun c hc => centreBracket_E_pow_mem_lCenter hC hl hodd hd hζ hw s hc⟩
  have hPF : ∀ s, P (deConciniKacSpecialization.F k C ζ s ^ l) := fun s => by
    refine ⟨(generator_pow_mem_lCenter hC hl hodd hd hζ hw s).2, fun c hc => ?_⟩
    have hω := fun z hz => map_chevalleySpec_lCenter hC hl hodd hd hζ (w := w) (b := z) hz
    have hinv := fun z => DFunLike.congr_fun (chevalleySpec_comp_self (k := k) (C := C) (ζ := ζ)) z
    rw [show centreBracket (deConciniKacSpecialization.F k C ζ s ^ l) c =
      chevalleySpec k C ζ (centreBracket
        (deConciniKacSpecialization.E k C ζ s ^ l)
        (chevalleySpec k C ζ c)) by
      rw [chevalleySpec_centreBracket (hcen _ (hPE s).1) (hcen _ (hω c hc)), map_pow,
        chevalleySpec_E]
      exact congrArg _ (hinv c).symm]
    exact hω _ ((hPE s).2 _ (hω c hc))
  have hroot : ∀ r : Fin w.length,
      P (deConciniKacSpecialization.posRootVector k C ζ w r ^ l) ∧
        P (deConciniKacSpecialization.negRootVector k C ζ w r ^ l) := by
    intro r
    rw [(specRootVector_eq_foldr hgood hC w r).1, (specRootVector_eq_foldr hgood hC w r).2,
      ← foldr_pow, ← foldr_pow]
    induction w.take r with
    | nil => exact ⟨hPE _, hPF _⟩
    | cons i v ih => exact ⟨hPT i _ ih.1, hPT i _ ih.2⟩
  have hPK : ∀ ν : I →₀ ℤ,
      P (deConciniKacSpecialization.K k C ζ ((l : ℤ) • ν)) := fun ν => by
    refine ⟨K_smul_mem_lCenter hgood w ν, fun c hc => ?_⟩
    set kν := deConciniKacSpecialization.K k C ζ ((l : ℤ) • ν) with hkν
    have hk : kν ∈ Z := K_smul_mem_lCenter hgood w ν
    have hswap : ∀ x, P x → centreBracket kν x ∈ Z := fun x hx => by
      rw [centreBracket_swap (hcen _ hx.1) (hcen _ hk)]
      exact neg_mem (hx.2 kν hk)
    obtain ⟨x, hx⟩ := dckLocalMk_surjective kν
    have hxc : dckLocalMk k C ζ x ∈ Subalgebra.center k
        (deConciniKacSpecialization k C ζ) := by rw [hx]; exact hcen _ hk
    rw [← hx, centreBracket_eq_dckAd hxc (hcen c hc)]
    refine dckAd_mem_adjoin hxc (fun g hg => ?_) hc
    change _ ∈ Z
    have hgZ : g ∈ Z := Algebra.subset_adjoin hg
    rw [← centreBracket_eq_dckAd hxc (hcen g hgZ), hx]
    rcases hg with ((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨s, rfl⟩) | ⟨s, rfl⟩
    · exact hswap _ (hroot r).1
    · exact hswap _ (hroot r).2
    · dsimp only
      rw [← mul_one (l : ℤ), ← smul_eq_mul, ← smul_single, hkν,
        centreBracket_K_K hC hl hodd hd hζ]
      exact zero_mem _
    · dsimp only
      rw [← mul_one (l : ℤ), ← mul_neg, ← smul_eq_mul, ← smul_single, hkν,
        centreBracket_K_K hC hl hodd hd hζ]
      exact zero_mem _
  rw [centreBracket_swap (hcen _ hb) (hcen _ ha)]
  refine neg_mem ?_
  obtain ⟨y, rfl⟩ := dckLocalMk_surjective b
  rw [centreBracket_eq_dckAd (hcen _ hb) (hcen _ ha)]
  refine dckAd_mem_adjoin (hcen _ hb) (fun g hg => ?_) ha
  change _ ∈ Z
  have hgZ : g ∈ Z := Algebra.subset_adjoin hg
  rw [← centreBracket_eq_dckAd (hcen _ hb) (hcen g hgZ),
    centreBracket_swap (hcen _ hgZ) (hcen _ hb)]
  refine neg_mem ?_
  rcases hg with ((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨s, rfl⟩) | ⟨s, rfl⟩
  · exact (hroot r).1.2 _ hb
  · exact (hroot r).2.2 _ hb
  · dsimp only
    rw [← mul_one (l : ℤ), ← smul_eq_mul, ← smul_single]
    exact (hPK _).2 _ hb
  · dsimp only
    rw [← mul_one (l : ℤ), ← mul_neg, ← smul_eq_mul, ← smul_single]
    exact (hPK _).2 _ hb

end Uq

end QuantumGroup
