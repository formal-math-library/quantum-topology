import Canon.Lemmas.Soergel.Rasmussen.Concentrated

/-!
# Concentration and the last row

Let `V` carry `n + 1` rows `(θ_i, π_i)` of commuting operators with `∑ θ_i π_i = 0`. The kernel
and the cokernel of the last `θ` carry the first `n` rows. This file proves that `V` is
concentrated (`Soergel.KoszulConcentrated`, top degree `n + 1`) when the kernel and the cokernel
are (top degree `n`), provided that the cycles of the cokernel lift to cycles of `V` and that the
last `π` acts on the cokernel as a unit multiple of a power of an operator with a left inverse:
`Soergel.KoszulConcentrated.of_last`. The chains on the sets with the last index and with
values in the kernel form a subcomplex, the chains on the sets without the last index with
values in the cokernel a quotient, and the homology of the contraction of `V` is an extension
of the homologies of the two.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {V V₁ V₂ : Type} [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]

/-! ### The quotient: the sets without the last index -/

/-- A map that kills the image of the last operator and intertwines the other operators
intertwines the contractions on the sets without the last index. -/
theorem koszulDiff_comp_up (θ : Fin (n + 1) → V →ₗ[k] V) (θ₂ : Fin n → V₂ →ₗ[k] V₂)
    (q : V →ₗ[k] V₂) (hq0 : ∀ v, q (θ (Fin.last n) v) = 0)
    (hqθ : ∀ i v, q (θ i.castSucc v) = θ₂ i (q v)) (φ : Finset (Fin (n + 1)) → V)
    (J : Finset (Fin n)) :
    koszulDiff θ₂ (fun J' => q (φ (up J'))) J = q (koszulDiff θ φ (up J)) := by
  rw [koszulDiff_up, map_add, map_zsmul, hq0, smul_zero, add_zero]
  exact koszulDiff_comp (fun i => θ i.castSucc) θ₂ q hqθ (fun J' => φ (up J')) J

/-- A map that intertwines the first operators intertwines the contractions on the sets with
the last index. -/
theorem koszulDiff_comp_upLast (θ : Fin (n + 1) → V →ₗ[k] V) (θ₂ : Fin n → V₂ →ₗ[k] V₂)
    (q : V →ₗ[k] V₂) (hqθ : ∀ i v, q (θ i.castSucc v) = θ₂ i (q v))
    (φ : Finset (Fin (n + 1)) → V) (J : Finset (Fin n)) :
    koszulDiff θ₂ (fun J' => q (φ (upLast J'))) J = q (koszulDiff θ φ (upLast J)) := by
  rw [koszulDiff_upLast]
  exact koszulDiff_comp (fun i => θ i.castSucc) θ₂ q hqθ (fun J' => φ (upLast J')) J

/-- A map that intertwines the first operators intertwines the exterior multiplications on the
sets without the last index. -/
theorem koszulWedge_comp_up (π : Fin (n + 1) → V →ₗ[k] V) (π₂ : Fin n → V₂ →ₗ[k] V₂)
    (q : V →ₗ[k] V₂) (hqπ : ∀ i v, q (π i.castSucc v) = π₂ i (q v))
    (φ : Finset (Fin (n + 1)) → V) (J : Finset (Fin n)) :
    koszulWedge π₂ (fun J' => q (φ (up J'))) J = q (koszulWedge π φ (up J)) := by
  rw [koszulWedge_up]
  exact congrFun (koszulWedge_compLeft_of_comm (fun i => π i.castSucc) π₂ q hqπ
    (fun J' => φ (up J'))) J

/-! ### The subcomplex: the sets with the last index -/

/-- The contraction of a family supported on the sets with the last index, with values in the
image of a map `ι` whose image the last operator kills. -/
theorem koszulDiff_join_zero (θ : Fin (n + 1) → V →ₗ[k] V) (θ₁ : Fin n → V₁ →ₗ[k] V₁)
    (ι : V₁ →ₗ[k] V) (hι0 : ∀ v, θ (Fin.last n) (ι v) = 0)
    (hιθ : ∀ i v, ι (θ₁ i v) = θ i.castSucc (ι v)) (ψ : Finset (Fin n) → V₁) :
    koszulDiff θ (join (fun _ => (0 : V)) fun J => ι (ψ J)) =
      join (fun _ => (0 : V)) fun J => ι (koszulDiff θ₁ ψ J) := by
  refine funext_split (fun J => ?_) (fun J => ?_)
  · rw [koszulDiff_up, join_up, join_upLast, hι0, smul_zero, add_zero]
    have h0 : (fun J' => join (fun _ => (0 : V)) (fun J => ι (ψ J)) (up J')) = 0 :=
      funext fun J' => join_up _ _ J'
    rw [h0, map_zero]
    rfl
  · rw [koszulDiff_upLast, join_upLast]
    have h1 : (fun J' => join (fun _ => (0 : V)) (fun J => ι (ψ J)) (upLast J')) =
        fun J' => ι (ψ J') := funext fun J' => join_upLast _ _ J'
    rw [h1]
    exact koszulDiff_comp θ₁ (fun i => θ i.castSucc) ι hιθ ψ J

/-- The exterior product of a family supported on the sets with the last index, with values in
the image of a map `ι` that intertwines the first operators. -/
theorem koszulWedge_join_zero (π : Fin (n + 1) → V →ₗ[k] V) (π₁ : Fin n → V₁ →ₗ[k] V₁)
    (ι : V₁ →ₗ[k] V) (hιπ : ∀ i v, ι (π₁ i v) = π i.castSucc (ι v)) (ψ : Finset (Fin n) → V₁) :
    koszulWedge π (join (fun _ => (0 : V)) fun J => ι (ψ J)) =
      join (fun _ => (0 : V)) fun J => ι (koszulWedge π₁ ψ J) := by
  refine funext_split (fun J => ?_) (fun J => ?_)
  · rw [koszulWedge_up, join_up]
    have h0 : (fun J' => join (fun _ => (0 : V)) (fun J => ι (ψ J)) (up J')) = 0 :=
      funext fun J' => join_up _ _ J'
    rw [h0, map_zero]
    rfl
  · rw [koszulWedge_upLast, join_upLast, join_up, map_zero, smul_zero, add_zero]
    have h1 : (fun J' => join (fun _ => (0 : V)) (fun J => ι (ψ J)) (upLast J')) =
        fun J' => ι (ψ J') := funext fun J' => join_upLast _ _ J'
    rw [h1]
    exact congrFun (koszulWedge_compLeft_of_comm π₁ (fun i => π i.castSucc) ι hιπ ψ) J

/-- The restriction to the sets of `c + 1` indices of a family supported on the sets with the
last index. -/
theorem cardComp_succ_join_zero (c : ℕ) (f : Finset (Fin n) → V) :
    cardComp k V (c + 1) (join (fun _ => (0 : V)) f) =
      join (fun _ => (0 : V)) (cardComp k V c f) := by
  refine funext_split (fun J => ?_) (fun J => ?_)
  · rw [cardComp_apply, join_up, join_up, ite_self]
  · rw [cardComp_apply, join_upLast, join_upLast, cardComp_apply, card_upLast]
    simp only [Nat.add_right_cancel_iff]

/-- A family supported on the sets with the last index has no component on the empty set. -/
theorem cardComp_zero_join_zero (f : Finset (Fin n) → V) :
    cardComp k V 0 (join (fun _ => (0 : V)) f) = 0 := by
  refine funext_split (fun J => ?_) (fun J => ?_)
  · rw [cardComp_apply, join_up, ite_self]
    rfl
  · rw [cardComp_apply, card_upLast, if_neg (Nat.succ_ne_zero _)]
    rfl

/-- The restriction of a cycle of the contraction to the sets of `c` indices is a cycle. -/
theorem koszulDiff_cardComp_eq_zero (θ : Fin n → V →ₗ[k] V) (c : ℕ) {f : Finset (Fin n) → V}
    (hf : koszulDiff θ f = 0) : koszulDiff θ (cardComp k V c f) = 0 := by
  cases c with
  | zero =>
    funext J
    rw [koszulDiff_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [cardComp_apply_of_ne f (by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
      exact Nat.succ_ne_zero _), map_zero, smul_zero]
  | succ c => rw [← cardComp_koszulDiff, hf, map_zero]

/-! ### The extension -/

section Exact

variable (θ : Fin (n + 1) → V →ₗ[k] V) (θ₁ : Fin n → V₁ →ₗ[k] V₁)
  (hθ : ∀ i j, θ i ∘ₗ θ j = θ j ∘ₗ θ i) (ι : V₁ →ₗ[k] V) (q : V →ₗ[k] V₂)
  (hι : Function.Injective ι) (hιr : LinearMap.range ι = LinearMap.ker (θ (Fin.last n)))
  (hqk : LinearMap.ker q = LinearMap.range (θ (Fin.last n)))
  (hιθ : ∀ i v, ι (θ₁ i v) = θ i.castSucc (ι v))

include hqk in
/-- A family whose values on the sets without the last index die in the cokernel of the last
operator differs by a boundary from a family that vanishes on these sets. -/
theorem exists_sub_koszulDiff_up_eq_zero (φ : Finset (Fin (n + 1)) → V)
    (hφ : ∀ J, q (φ (up J)) = 0) :
    ∃ Ω : Finset (Fin (n + 1)) → V, ∀ J, (φ - koszulDiff θ Ω) (up J) = 0 := by
  have h1 : ∀ J, ∃ ω, θ (Fin.last n) ω = φ (up J) := fun J => by
    have : φ (up J) ∈ LinearMap.ker q := hφ J
    rw [hqk] at this
    exact this
  choose ω hω using h1
  refine ⟨join (fun _ => (0 : V)) fun J => ((-1 : ℤ) ^ J.card) • ω J, fun J => ?_⟩
  rw [Pi.sub_apply, koszulDiff_up, join_upLast, map_zsmul, smul_smul, ← mul_pow, hω]
  have h0 : (fun J' => join (fun _ => (0 : V)) (fun J => ((-1 : ℤ) ^ J.card) • ω J) (up J')) =
      0 := funext fun J' => join_up _ _ J'
  rw [h0, map_zero]
  simp

include hιr in
/-- A family that vanishes on the sets without the last index, and whose contraction vanishes
on these sets, is supported on the sets with the last index with values in the kernel of the
last operator. -/
theorem exists_eq_join_zero (φ : Finset (Fin (n + 1)) → V) (hφ : ∀ J, φ (up J) = 0)
    (hd : ∀ J, koszulDiff θ φ (up J) = 0) :
    ∃ χ : Finset (Fin n) → V₁, φ = join (fun _ => (0 : V)) fun J => ι (χ J) := by
  have h1 : ∀ J, ∃ χ, ι χ = φ (upLast J) := fun J => by
    have h2 := hd J
    rw [koszulDiff_up] at h2
    have h0 : (fun J' => φ (up J')) = 0 := funext hφ
    rw [h0, map_zero, Pi.zero_apply, zero_add] at h2
    have h3 : θ (Fin.last n) (φ (upLast J)) = 0 := by
      have h4 := congrArg (fun v => ((-1 : ℤ) ^ J.card) • v) h2
      simp only [smul_smul, ← mul_pow, smul_zero] at h4
      simpa using h4
    have : φ (upLast J) ∈ LinearMap.range ι := by
      rw [hιr]
      exact h3
    exact this
  choose χ hχ using h1
  refine ⟨χ, funext_split (fun J => ?_) (fun J => ?_)⟩
  · rw [join_up, hφ]
  · rw [join_upLast, hχ]

include hθ hι hιr hqk hιθ in
/-- Exactness in the middle: a cycle whose image in the quotient vanishes is, up to a
boundary, a cycle of the subcomplex. -/
theorem exists_eq_join_zero_add_koszulDiff (x : Finset (Fin (n + 1)) → V)
    (hx : koszulDiff θ x = 0) (hq : ∀ J, q (x (up J)) = 0) :
    ∃ (ψ : Finset (Fin n) → V₁) (u : Finset (Fin (n + 1)) → V), koszulDiff θ₁ ψ = 0 ∧
      x = (join (fun _ => (0 : V)) fun J => ι (ψ J)) + koszulDiff θ u := by
  have hι0 : ∀ v, θ (Fin.last n) (ι v) = 0 := fun v => by
    have : ι v ∈ LinearMap.ker (θ (Fin.last n)) := hιr ▸ LinearMap.mem_range_self ι v
    exact this
  obtain ⟨Ω, hΩ⟩ := exists_sub_koszulDiff_up_eq_zero θ q hqk x hq
  have hd : koszulDiff θ (x - koszulDiff θ Ω) = 0 := by
    rw [map_sub, hx, koszulDiff_koszulDiff θ hθ, sub_zero]
  obtain ⟨ψ, hψ⟩ := exists_eq_join_zero θ ι hιr (x - koszulDiff θ Ω) hΩ
    (fun J => by rw [hd]; rfl)
  refine ⟨ψ, Ω, ?_, ?_⟩
  · have h1 := koszulDiff_join_zero θ θ₁ ι hι0 hιθ ψ
    rw [← hψ, hd] at h1
    funext J
    have h2 := congrFun h1 (upLast J)
    rw [join_upLast, Pi.zero_apply] at h2
    have h3 : ι (koszulDiff θ₁ ψ J) = ι 0 := by
      rw [map_zero]
      exact h2.symm
    exact hι h3
  · rw [← hψ]
    abel

end Exact

/-- The families supported on the sets with the last index add up. -/
theorem join_zero_add (f g : Finset (Fin n) → V) :
    join (fun _ => (0 : V)) (f + g) = join (fun _ => (0 : V)) f + join (fun _ => (0 : V)) g := by
  refine funext_split (fun J => ?_) (fun J => ?_)
  · rw [Pi.add_apply, join_up, join_up, join_up, add_zero]
  · rw [Pi.add_apply, join_upLast, join_upLast, join_upLast, Pi.add_apply]

/-- The family supported on the sets with the last index with the values zero is zero. -/
theorem join_zero_zero : join (fun _ => (0 : V)) (fun _ : Finset (Fin n) => (0 : V)) = 0 := by
  refine funext_split (fun J => ?_) (fun J => ?_)
  · rw [join_up]
    rfl
  · rw [join_upLast]
    rfl

section Main

variable (θ π : Fin (n + 1) → V →ₗ[k] V) (θ₁ π₁ : Fin n → V₁ →ₗ[k] V₁)
  (θ₂ π₂ : Fin n → V₂ →ₗ[k] V₂)

/-- Injectivity on homology of the inclusion of the subcomplex: a chain of the subcomplex that
is a boundary of the contraction of `V` is a boundary of the subcomplex, when the cycles of the
quotient lift to cycles of `V`. -/
theorem mem_range_koszulDiff_of_join_zero_mem_range (hθ : ∀ i j, θ i ∘ₗ θ j = θ j ∘ₗ θ i)
    (ι : V₁ →ₗ[k] V) (q : V →ₗ[k] V₂) (hι : Function.Injective ι)
    (hιr : LinearMap.range ι = LinearMap.ker (θ (Fin.last n)))
    (hqk : LinearMap.ker q = LinearMap.range (θ (Fin.last n)))
    (hιθ : ∀ i v, ι (θ₁ i v) = θ i.castSucc (ι v))
    (hqθ : ∀ i v, q (θ i.castSucc v) = θ₂ i (q v))
    (hlift : ∀ ψ : Finset (Fin n) → V₂, koszulDiff θ₂ ψ = 0 →
      ∃ φ : Finset (Fin (n + 1)) → V, koszulDiff θ φ = 0 ∧ (fun J => q (φ (up J))) = ψ)
    (ψ : Finset (Fin n) → V₁)
    (hψ : (join (fun _ => (0 : V)) fun J => ι (ψ J)) ∈ LinearMap.range (koszulDiff θ)) :
    ψ ∈ LinearMap.range (koszulDiff θ₁) := by
  obtain ⟨φ, hφ⟩ := hψ
  have hq0 : ∀ v, q (θ (Fin.last n) v) = 0 := fun v => by
    have : θ (Fin.last n) v ∈ LinearMap.ker q := hqk ▸ LinearMap.mem_range_self _ v
    exact this
  have hι0 : ∀ v, θ (Fin.last n) (ι v) = 0 := fun v => by
    have : ι v ∈ LinearMap.ker (θ (Fin.last n)) := hιr ▸ LinearMap.mem_range_self ι v
    exact this
  have hξ : koszulDiff θ₂ (fun J => q (φ (up J))) = 0 := by
    funext J
    rw [koszulDiff_comp_up θ θ₂ q hq0 hqθ φ J, hφ, join_up, map_zero]
    rfl
  obtain ⟨φ', hφ', hQ⟩ := hlift _ hξ
  have h1 : ∀ J, q ((φ - φ') (up J)) = 0 := fun J => by
    rw [Pi.sub_apply, map_sub, sub_eq_zero]
    exact (congrFun hQ J).symm
  obtain ⟨Ω, hΩ⟩ := exists_sub_koszulDiff_up_eq_zero θ q hqk (φ - φ') h1
  have hd : koszulDiff θ (φ - φ' - koszulDiff θ Ω) =
      join (fun _ => (0 : V)) fun J => ι (ψ J) := by
    rw [map_sub, map_sub, hφ, hφ', koszulDiff_koszulDiff θ hθ, sub_zero, sub_zero]
  obtain ⟨χ, hχ⟩ := exists_eq_join_zero θ ι hιr (φ - φ' - koszulDiff θ Ω) hΩ
    (fun J => by rw [hd, join_up])
  refine ⟨χ, ?_⟩
  have h2 := koszulDiff_join_zero θ θ₁ ι hι0 hιθ χ
  rw [← hχ, hd] at h2
  funext J
  have h3 := congrFun h2 (upLast J)
  rw [join_upLast, join_upLast] at h3
  exact (hι h3).symm

/-- The contraction vanishes on the full set of indices. -/
theorem koszulDiff_univ (θ : Fin n → V →ₗ[k] V) (f : Finset (Fin n) → V) :
    koszulDiff θ f Finset.univ = 0 := by
  rw [koszulDiff_apply, Finset.compl_univ, Finset.sum_empty]

/-- A power of a left inverse is a left inverse of the power. -/
theorem pow_apply_pow_of_comp_eq_id {Y S : V →ₗ[k] V} (hSY : S ∘ₗ Y = LinearMap.id) (N : ℕ)
    (v : V) : (S ^ N) ((Y ^ N) v) = v := by
  induction N generalizing v with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ, pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    have h : S (Y ((Y ^ N) v)) = (Y ^ N) v := LinearMap.congr_fun hSY _
    rw [h, ih]

/-- The top degree of the quotient. Let `x` be a cycle supported on the sets of `n` of the
`n + 1` indices whose exterior product vanishes on the full set. If the last `π` acts on the
quotient as a unit multiple of a power of an operator with a left inverse that commutes with
the rows, the image of `x` in the quotient is the exterior product of a cycle. -/
theorem exists_comp_up_eq_koszulWedge_of_top (q : V →ₗ[k] V₂)
    (hqθ : ∀ i v, q (θ i.castSucc v) = θ₂ i (q v)) (hqπ : ∀ i v, q (π i.castSucc v) = π₂ i (q v))
    (Y S : V₂ →ₗ[k] V₂) (c : k) (hc : IsUnit c) (N : ℕ) (hSY : S ∘ₗ Y = LinearMap.id)
    (hSθ : ∀ i, S ∘ₗ θ₂ i = θ₂ i ∘ₗ S) (hSπ : ∀ i, S ∘ₗ π₂ i = π₂ i ∘ₗ S)
    (hqlast : ∀ v, q (π (Fin.last n) v) = c • (Y ^ N) (q v))
    (x : Finset (Fin (n + 1)) → V) (hx : ∀ I, I.card ≠ n → x I = 0)
    (hδ : koszulDiff θ x = 0) (hν : koszulWedge π x (upLast Finset.univ) = 0) :
    ∃ y₀ : Finset (Fin n) → V₂, koszulDiff θ₂ y₀ = 0 ∧
      (fun J => q (x (up J))) = koszulWedge π₂ y₀ := by
  obtain ⟨cu, rfl⟩ := hc
  have hSN : ∀ v, (S ^ N) ((Y ^ N) v) = v := pow_apply_pow_of_comp_eq_id hSY N
  have hSNθ : ∀ i v, (S ^ N) (θ₂ i v) = θ₂ i ((S ^ N) v) := fun i v =>
    LinearMap.congr_fun (Commute.pow_left (hSθ i : Commute S (θ₂ i)) N).eq v
  have hSNπ : ∀ i v, (S ^ N) (π₂ i v) = π₂ i ((S ^ N) v) := fun i v =>
    LinearMap.congr_fun (Commute.pow_left (hSπ i : Commute S (π₂ i)) N).eq v
  obtain ⟨T, hT⟩ : ∃ T : V₂ →ₗ[k] V₂, T = (-((-1 : k) ^ n * ↑cu⁻¹)) • S ^ N := ⟨_, rfl⟩
  have hTθ : ∀ i v, T (θ₂ i v) = θ₂ i (T v) := fun i v => by
    rw [hT, LinearMap.smul_apply, LinearMap.smul_apply, hSNθ, map_smul]
  have hTπ : ∀ i v, T (π₂ i v) = π₂ i (T v) := fun i v => by
    rw [hT, LinearMap.smul_apply, LinearMap.smul_apply, hSNπ, map_smul]
  have hη : koszulDiff θ₂ (fun J => q (x (upLast J))) = 0 := by
    funext J
    rw [koszulDiff_comp_upLast θ θ₂ q hqθ x J, hδ]
    exact map_zero q
  refine ⟨fun J => T (q (x (upLast J))), ?_, ?_⟩
  · funext J
    rw [koszulDiff_comp θ₂ θ₂ T hTθ (fun J => q (x (upLast J))) J, hη]
    exact map_zero _
  · funext J
    have hw : koszulWedge π₂ (fun J => T (q (x (upLast J)))) J =
        T (koszulWedge π₂ (fun J => q (x (upLast J))) J) :=
      congrFun (koszulWedge_compLeft_of_comm π₂ π₂ T hTπ (fun J => q (x (upLast J)))) J
    rw [hw]
    by_cases hJ : J = Finset.univ
    · subst hJ
      have h1 := congrArg q (koszulWedge_upLast π x Finset.univ)
      rw [hν, map_zero, map_add, map_zsmul, hqlast, Finset.card_univ, Fintype.card_fin] at h1
      have h2 : q (koszulWedge (fun i => π i.castSucc) (fun J' => x (upLast J')) Finset.univ) =
          koszulWedge π₂ (fun J' => q (x (upLast J'))) Finset.univ :=
        (congrFun (koszulWedge_compLeft_of_comm (fun i => π i.castSucc) π₂ q hqπ
          (fun J' => x (upLast J'))) Finset.univ).symm
      rw [h2] at h1
      have h3 : koszulWedge π₂ (fun J' => q (x (upLast J'))) Finset.univ =
          -(((-1 : k) ^ n) • ((cu : k) • (Y ^ N) (q (x (up Finset.univ))))) := by
        rw [eq_neg_iff_add_eq_zero]
        have h5 : ((-1 : ℤ) ^ n) • ((cu : k) • (Y ^ N) (q (x (up Finset.univ)))) =
            ((-1 : k) ^ n) • ((cu : k) • (Y ^ N) (q (x (up Finset.univ)))) := by
          rw [← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one]
        rw [← h5]
        exact h1.symm
      rw [h3, hT, LinearMap.smul_apply, map_neg, map_smul, map_smul, hSN, smul_neg, neg_smul,
        neg_neg, smul_smul, smul_smul]
      have h4 : (-1 : k) ^ n * ↑cu⁻¹ * (-1 : k) ^ n * ↑cu = 1 := by
        have h5 : (-1 : k) ^ n * (-1 : k) ^ n = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        rw [mul_assoc, mul_mul_mul_comm, h5, Units.inv_mul, one_mul]
      rw [h4, one_smul]
    · have hJn : J.card ≠ n := fun h => hJ (by
        rw [← Finset.card_eq_iff_eq_univ, h, Fintype.card_fin])
      rw [hx (up J) (by rw [card_up]; exact hJn), map_zero, koszulWedge_apply]
      have h0 : ∑ i ∈ J, koszulSign J i • π₂ i (q (x (upLast (J.erase i)))) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [hx (upLast (J.erase i)) (by
            rw [card_upLast, Finset.card_erase_of_mem hi]
            have : 0 < J.card := Finset.card_pos.mpr ⟨i, hi⟩
            omega), map_zero, map_zero, smul_zero]
      rw [h0, map_zero]

/-- **The last row.** Let `V` carry `n + 1` rows `(θ_i, π_i)` of commuting operators with
`∑ θ_i π_i = 0`, and let the kernel `V₁` (via `ι`) and the cokernel `V₂` (via `q`) of the last
`θ` carry the first `n` rows. Suppose that the last `π` acts on `V₂` as a unit multiple of a
power of an operator with a left inverse commuting with the rows, and that every cycle of the
contraction of `V₂` is the image of a cycle of `V`. If `V₁` and `V₂` are concentrated, then so
is `V`. -/
theorem KoszulConcentrated.of_last (hθ : ∀ i j, θ i ∘ₗ θ j = θ j ∘ₗ θ i)
    (hπ : ∀ i j, π i ∘ₗ π j = π j ∘ₗ π i) (hθπ : ∀ i j, θ i ∘ₗ π j = π j ∘ₗ θ i)
    (hsum : ∑ i, θ i ∘ₗ π i = 0) (ι : V₁ →ₗ[k] V) (q : V →ₗ[k] V₂) (hι : Function.Injective ι)
    (hιr : LinearMap.range ι = LinearMap.ker (θ (Fin.last n)))
    (hq : Function.Surjective q) (hqk : LinearMap.ker q = LinearMap.range (θ (Fin.last n)))
    (hιθ : ∀ i v, ι (θ₁ i v) = θ i.castSucc (ι v)) (hιπ : ∀ i v, ι (π₁ i v) = π i.castSucc (ι v))
    (hqθ : ∀ i v, q (θ i.castSucc v) = θ₂ i (q v)) (hqπ : ∀ i v, q (π i.castSucc v) = π₂ i (q v))
    (Y S : V₂ →ₗ[k] V₂) (c : k) (hc : IsUnit c) (N : ℕ) (hSY : S ∘ₗ Y = LinearMap.id)
    (hSθ : ∀ i, S ∘ₗ θ₂ i = θ₂ i ∘ₗ S) (hSπ : ∀ i, S ∘ₗ π₂ i = π₂ i ∘ₗ S)
    (hqlast : ∀ v, q (π (Fin.last n) v) = c • (Y ^ N) (q v))
    (hlift : ∀ ψ : Finset (Fin n) → V₂, koszulDiff θ₂ ψ = 0 →
      ∃ φ : Finset (Fin (n + 1)) → V, koszulDiff θ φ = 0 ∧ (fun J => q (φ (up J))) = ψ)
    (h₁ : KoszulConcentrated θ₁ π₁) (h₂ : KoszulConcentrated θ₂ π₂) :
    KoszulConcentrated θ π := by
  intro d hd x hx hδ hw
  obtain ⟨w, hw⟩ := hw
  have hq0 : ∀ v, q (θ (Fin.last n) v) = 0 := fun v => by
    have : θ (Fin.last n) v ∈ LinearMap.ker q := hqk ▸ LinearMap.mem_range_self _ v
    exact this
  have hι0 : ∀ v, θ (Fin.last n) (ι v) = 0 := fun v => by
    have : ι v ∈ LinearMap.ker (θ (Fin.last n)) := hιr ▸ LinearMap.mem_range_self ι v
    exact this
  have hanti : ∀ f, koszulDiff θ (koszulWedge π f) = -koszulWedge π (koszulDiff θ f) := by
    intro f
    have h := koszulDiff_koszulWedge_add θ π hθπ f
    have h0 : (fun I => ∑ i, θ i (π i (f I))) = 0 := by
      funext I
      have h' := LinearMap.congr_fun hsum (f I)
      rw [LinearMap.sum_apply] at h'
      exact h'
    rw [h0] at h
    exact eq_neg_of_add_eq_zero_left h
  -- the image of `x` in the quotient is an exterior product up to a boundary
  have claim : ∃ y₀ u₀ : Finset (Fin n) → V₂, koszulDiff θ₂ y₀ = 0 ∧
      (fun J => q (x (up J))) = koszulWedge π₂ y₀ + koszulDiff θ₂ u₀ := by
    by_cases hdn : d < n
    · refine h₂ d hdn _ (fun I hI => ?_) ?_ ⟨fun J => q (w (up J)), ?_⟩
      · rw [hx (up I) (by rw [card_up]; exact hI), map_zero]
      · funext J
        rw [koszulDiff_comp_up θ θ₂ q hq0 hqθ x J, hδ]
        exact map_zero q
      · funext J
        rw [koszulDiff_comp_up θ θ₂ q hq0 hqθ w J, hw, koszulWedge_comp_up π π₂ q hqπ x J]
    · have hdn' : d = n := by omega
      subst hdn'
      obtain ⟨y₀, hy₀, hξ⟩ := exists_comp_up_eq_koszulWedge_of_top θ π θ₂ π₂ q hqθ hqπ Y S c hc N
        hSY hSθ hSπ hqlast x hx hδ (by
          rw [← hw, koszulDiff_upLast]
          exact koszulDiff_univ _ _)
      exact ⟨y₀, 0, hy₀, by rw [hξ, map_zero, add_zero]⟩
  obtain ⟨y₀, u₀, hy₀, hξ⟩ := claim
  -- lift the two families to `V` and subtract
  obtain ⟨y₁, hy₁, hQy₁⟩ := hlift y₀ hy₀
  choose u₁ hu₁ using fun J => hq (u₀ J)
  obtain ⟨u₂, hu₂⟩ : ∃ u₂ : Finset (Fin (n + 1)) → V, u₂ = join u₁ (fun _ => (0 : V)) :=
    ⟨_, rfl⟩
  have hQu₂ : (fun J => q (u₂ (up J))) = u₀ := funext fun J => by rw [hu₂, join_up, hu₁]
  obtain ⟨x₁, hx₁def⟩ : ∃ x₁, x₁ = x - koszulWedge π y₁ - koszulDiff θ u₂ := ⟨_, rfl⟩
  have hQx₁ : ∀ J, q (x₁ (up J)) = 0 := fun J => by
    have e1 := koszulWedge_comp_up π π₂ q hqπ y₁ J
    have e2 := koszulDiff_comp_up θ θ₂ q hq0 hqθ u₂ J
    rw [hQy₁] at e1
    rw [hQu₂] at e2
    have e3 := congrFun hξ J
    rw [Pi.add_apply, e1, e2] at e3
    rw [hx₁def, Pi.sub_apply, Pi.sub_apply, map_sub, map_sub, e3]
    abel
  have hδx₁ : koszulDiff θ x₁ = 0 := by
    rw [hx₁def, map_sub, map_sub, hδ, hanti, hy₁, map_zero, neg_zero,
      koszulDiff_koszulDiff θ hθ, sub_zero, sub_zero]
  obtain ⟨ψ, u₃, hψ, hx₁⟩ :=
    exists_eq_join_zero_add_koszulDiff θ θ₁ hθ ι q hι hιr hqk hιθ x₁ hδx₁ hQx₁
  have hxeq : x = koszulWedge π y₁ + (join (fun _ => (0 : V)) fun J => ι (ψ J)) +
      koszulDiff θ (u₂ + u₃) := by
    have h : x = x₁ + koszulWedge π y₁ + koszulDiff θ u₂ := by
      rw [hx₁def]
      abel
    rw [h, hx₁, map_add]
    abel
  cases d with
  | zero =>
    refine ⟨0, cardComp k V 1 (u₂ + u₃), map_zero _, ?_⟩
    have h := congrArg (cardComp k V 0) hxeq
    rw [cardComp_eq_self hx, map_add, map_add, cardComp_zero_koszulWedge,
      cardComp_zero_join_zero, cardComp_koszulDiff, zero_add, zero_add] at h
    rw [map_zero, zero_add]
    exact h
  | succ d' =>
    -- the exterior product of the part in the subcomplex is a boundary
    have hνJ : koszulWedge π (join (fun _ => (0 : V)) fun J => ι (ψ J)) =
        koszulDiff θ (w + koszulWedge π (u₂ + u₃)) := by
      have h := congrArg (koszulWedge π) hxeq
      rw [map_add, map_add, koszulWedge_koszulWedge π hπ, zero_add] at h
      rw [map_add, hw, hanti, h]
      abel
    rw [koszulWedge_join_zero π π₁ ι hιπ ψ] at hνJ
    obtain ⟨t, ht⟩ := mem_range_koszulDiff_of_join_zero_mem_range θ θ₁ θ₂ hθ ι q hι hιr hqk hιθ
      hqθ hlift (koszulWedge π₁ ψ) ⟨_, hνJ.symm⟩
    obtain ⟨ψ₂, u₄, hψ₂, hψ'⟩ := h₁ d' (by omega) (cardComp k V₁ d' ψ)
      (fun I hI => cardComp_apply_of_ne ψ hI) (koszulDiff_cardComp_eq_zero θ₁ d' hψ)
      ⟨cardComp k V₁ (d' + 2) t, by rw [← cardComp_koszulDiff, ht, cardComp_koszulWedge]⟩
    have hJ' : (join (fun _ => (0 : V)) fun J => ι (cardComp k V₁ d' ψ J)) =
        koszulWedge π (join (fun _ => (0 : V)) fun J => ι (ψ₂ J)) +
          koszulDiff θ (join (fun _ => (0 : V)) fun J => ι (u₄ J)) := by
      rw [koszulWedge_join_zero π π₁ ι hιπ ψ₂, koszulDiff_join_zero θ θ₁ ι hι0 hιθ u₄,
        ← join_zero_add, hψ']
      congr 1
      funext J
      exact map_add ι _ _
    refine ⟨cardComp k V d' y₁ + join (fun _ => (0 : V)) fun J => ι (ψ₂ J),
      cardComp k V (d' + 2) (u₂ + u₃) + join (fun _ => (0 : V)) fun J => ι (u₄ J), ?_, ?_⟩
    · rw [map_add, koszulDiff_cardComp_eq_zero θ d' hy₁,
        koszulDiff_join_zero θ θ₁ ι hι0 hιθ ψ₂, hψ₂, zero_add]
      have h0 : (fun J => ι ((0 : Finset (Fin n) → V₁) J)) = fun _ => (0 : V) :=
        funext fun J => map_zero ι
      rw [h0, join_zero_zero]
    · have h := congrArg (cardComp k V (d' + 1)) hxeq
      rw [cardComp_eq_self hx, map_add, map_add, cardComp_koszulWedge, cardComp_succ_join_zero,
        cardComp_compLeft ι d' ψ, cardComp_koszulDiff, hJ'] at h
      rw [h]
      simp only [map_add]
      abel

end Main

end Soergel
