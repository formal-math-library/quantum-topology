import Canon.Lemmas.Soergel.KoszulChain
import Canon.Lemmas.Soergel.Hochschild

/-!
# Triply graded homology and quotients by regular sequences

For a complex `P` of graded bimodules over the polynomial ring in `n + 1` variables, the
quotient `P.quotLast` of `P` by the image of the operator `m ↦ x m - m x` of the last variable
is a complex of graded bimodules over the polynomial ring in the first `n` variables.  If this
operator is injective, the Koszul complex of `P` in `n + 1` variables and the Koszul complex of
the quotient in `n` variables have the same homology, compatibly with the differentials of the
complexes, so that `P` and `P.quotLast` have the same triply graded homology
(`tripleHomology_quotLast`).  Repeating this for a regular sequence gives
`tripleHomology_equiv_of_regular`: a complex over the polynomial ring in `n + m` variables on
which the operators of the last `m` variables form a regular sequence has the same triply
graded homology as its quotient by the images of these operators.

The Koszul complex in `n + 1` variables is split according to whether a set of indices
contains the last index (`up`, `upLast`, `koszulDiff_up`, `koszulDiff_upLast`).
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

section Split

/-- A set of indices of `Fin n`, read in `Fin (n + 1)`. -/
def up (J : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  J.map Fin.castSuccEmb

/-- A set of indices of `Fin n`, read in `Fin (n + 1)`, together with the last index. -/
def upLast (J : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (up J)

/-- The indices of `Fin n` that lie in a set of indices of `Fin (n + 1)`. -/
def down (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun j => j.castSucc ∈ S

theorem mem_up {J : Finset (Fin n)} {j : Fin n} : j.castSucc ∈ up J ↔ j ∈ J := by
  simp [up]

theorem last_notMem_up (J : Finset (Fin n)) : Fin.last n ∉ up J := by
  simp [up, Fin.castSucc_ne_last]

theorem card_up (J : Finset (Fin n)) : (up J).card = J.card :=
  Finset.card_map _

theorem card_upLast (J : Finset (Fin n)) : (upLast J).card = J.card + 1 := by
  rw [upLast, Finset.card_insert_of_notMem (last_notMem_up J), card_up]

theorem down_up (J : Finset (Fin n)) : down (up J) = J := by
  ext j
  simp [down, mem_up]

theorem down_upLast (J : Finset (Fin n)) : down (upLast J) = J := by
  ext j
  simp [down, upLast, mem_up, Fin.castSucc_ne_last]

theorem up_down {S : Finset (Fin (n + 1))} (h : Fin.last n ∉ S) : up (down S) = S := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [last_notMem_up, h]
  · simp [mem_up, down]

theorem upLast_down {S : Finset (Fin (n + 1))} (h : Fin.last n ∈ S) : upLast (down S) = S := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [upLast, h]
  · simp [upLast, mem_up, down, Fin.castSucc_ne_last]

theorem funext_split {α : Type*} {f g : Finset (Fin (n + 1)) → α}
    (h0 : ∀ J, f (up J) = g (up J)) (h1 : ∀ J, f (upLast J) = g (upLast J)) : f = g := by
  funext S
  by_cases h : Fin.last n ∈ S
  · rw [← upLast_down h]
    exact h1 _
  · rw [← up_down h]
    exact h0 _

/-- The function on the sets of indices of `Fin (n + 1)` with the values `f₀` on the sets
without the last index and `f₁` on the sets with the last index. -/
def join {α : Type*} (f₀ f₁ : Finset (Fin n) → α) (S : Finset (Fin (n + 1))) : α :=
  if Fin.last n ∈ S then f₁ (down S) else f₀ (down S)

theorem join_up {α : Type*} (f₀ f₁ : Finset (Fin n) → α) (J : Finset (Fin n)) :
    join f₀ f₁ (up J) = f₀ J := by
  rw [join, if_neg (last_notMem_up J), down_up]

theorem join_upLast {α : Type*} (f₀ f₁ : Finset (Fin n) → α) (J : Finset (Fin n)) :
    join f₀ f₁ (upLast J) = f₁ J := by
  rw [join, if_pos (show Fin.last n ∈ upLast J from Finset.mem_insert_self _ _), down_upLast]

theorem compl_up (J : Finset (Fin n)) : (up J)ᶜ = insert (Fin.last n) (up Jᶜ) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [last_notMem_up]
  · simp [mem_up, Fin.castSucc_ne_last]

theorem compl_upLast (J : Finset (Fin n)) : (upLast J)ᶜ = up Jᶜ := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [upLast, last_notMem_up]
  · simp [upLast, mem_up, Fin.castSucc_ne_last]

theorem insert_castSucc_up (j : Fin n) (J : Finset (Fin n)) :
    insert j.castSucc (up J) = up (insert j J) := by
  rw [up, up, Finset.map_insert]
  rfl

theorem insert_castSucc_upLast (j : Fin n) (J : Finset (Fin n)) :
    insert j.castSucc (upLast J) = upLast (insert j J) := by
  rw [upLast, upLast, Finset.insert_comm, insert_castSucc_up]

theorem card_filter_lt_castSucc_up (J : Finset (Fin n)) (j : Fin n) :
    ((up J).filter (fun i => i < j.castSucc)).card = (J.filter (fun i => i < j)).card := by
  rw [up, Finset.filter_map, Finset.card_map]
  rfl

theorem card_filter_lt_castSucc_upLast (J : Finset (Fin n)) (j : Fin n) :
    ((upLast J).filter (fun i => i < j.castSucc)).card = (J.filter (fun i => i < j)).card := by
  rw [upLast, Finset.filter_insert, if_neg (not_lt.mpr (Fin.le_last _)),
    card_filter_lt_castSucc_up]

theorem filter_lt_last_upLast (J : Finset (Fin n)) :
    (upLast J).filter (fun i => i < Fin.last n) = up J := by
  rw [upLast, Finset.filter_insert, if_neg (lt_irrefl _)]
  refine Finset.filter_true_of_mem fun i hi => ?_
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
  exact Fin.castSucc_lt_last j

variable {V : Type} [AddCommGroup V] [Module k V]

/-- The Koszul differential on a set of indices without the last index. -/
theorem koszulDiff_up (θ : Fin (n + 1) → V →ₗ[k] V) (f : Finset (Fin (n + 1)) → V)
    (J : Finset (Fin n)) :
    koszulDiff θ f (up J) =
      koszulDiff (fun i => θ i.castSucc) (fun J' => f (up J')) J +
        ((-1 : ℤ) ^ J.card) • θ (Fin.last n) (f (upLast J)) := by
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
  rw [compl_up, Finset.sum_insert (last_notMem_up _), add_comm]
  congr 1
  · rw [up, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    show ((-1 : ℤ) ^ ((insert j.castSucc (up J)).filter (fun i => i < j.castSucc)).card) •
      θ j.castSucc (f (insert j.castSucc (up J))) = _
    rw [insert_castSucc_up, card_filter_lt_castSucc_up]
  · show ((-1 : ℤ) ^ ((upLast J).filter (fun i => i < Fin.last n)).card) •
      θ (Fin.last n) (f (upLast J)) = _
    rw [filter_lt_last_upLast, card_up]

/-- The Koszul differential on a set of indices with the last index. -/
theorem koszulDiff_upLast (θ : Fin (n + 1) → V →ₗ[k] V) (f : Finset (Fin (n + 1)) → V)
    (J : Finset (Fin n)) :
    koszulDiff θ f (upLast J) =
      koszulDiff (fun i => θ i.castSucc) (fun J' => f (upLast J')) J := by
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
  rw [compl_upLast, up, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  show ((-1 : ℤ) ^ ((insert j.castSucc (upLast J)).filter (fun i => i < j.castSucc)).card) •
    θ j.castSucc (f (insert j.castSucc (upLast J))) = _
  rw [insert_castSucc_upLast, card_filter_lt_castSucc_upLast]

/-- The Koszul differential of a family with the sign `(-1) ^ |J|` at the set `J`. -/
theorem koszulDiff_sign (θ : Fin n → V →ₗ[k] V) (y : Finset (Fin n) → V)
    (J : Finset (Fin n)) :
    koszulDiff θ (fun J' => ((-1 : ℤ) ^ J'.card) • y J') J =
      ((-1 : ℤ) ^ (J.card + 1)) • koszulDiff θ y J := by
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi), map_zsmul, smul_comm]

/-- The Koszul differential of commuting endomorphisms squares to zero. -/
theorem koszulDiff_koszulDiff (θ : Fin n → V →ₗ[k] V) (hθ : ∀ i j, θ i ∘ₗ θ j = θ j ∘ₗ θ i)
    (f : Finset (Fin n) → V) : koszulDiff θ (koszulDiff θ f) = 0 := by
  have hself : ∀ (J : Finset (Fin n)) (i : Fin n),
      ((insert i J).filter (fun j => j < i)).card = (J.filter (fun j => j < i)).card :=
    fun J i => by rw [Finset.filter_insert, if_neg (lt_irrefl i)]
  have hlt : ∀ (J : Finset (Fin n)) {i j : Fin n}, i < j → i ∉ J →
      ((insert i J).filter (fun l => l < j)).card = (J.filter (fun l => l < j)).card + 1 :=
    fun J i j h hi => by
      rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem (by simp [hi])]
  have hgt : ∀ (J : Finset (Fin n)) {i j : Fin n}, j < i →
      ((insert i J).filter (fun l => l < j)).card = (J.filter (fun l => l < j)).card :=
    fun J i j h => by rw [Finset.filter_insert, if_neg (not_lt.mpr h.le)]
  funext J
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul, Finset.smul_sum,
    smul_smul, Pi.zero_apply]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hx
    obtain ⟨hi, hji, hj⟩ := hx
    have hc : θ j (θ i (f (insert i (insert j J)))) = θ i (θ j (f (insert j (insert i J)))) := by
      rw [Finset.insert_comm i j J]
      exact (LinearMap.congr_fun (hθ i j) _).symm
    simp only [hself]
    rw [hc, ← add_smul]
    convert zero_smul ℤ _
    rcases lt_or_gt_of_ne hji with h | h
    · rw [hlt J h hj, hgt J h, pow_succ]
      ring
    · rw [hlt J h hi, hgt J h, pow_succ]
      ring
  · rintro ⟨i, j⟩ hx _
    simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hx
    intro h
    apply hx.2.1
    simp only [Sigma.mk.injEq] at h
    exact h.1
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hx ⊢
    exact ⟨hx.2.2, fun h => hx.2.1 h.symm, hx.1⟩
  · rintro ⟨i, j⟩ hx
    rfl

end Split


namespace BimoduleComplex

theorem theta_xl (M : BimoduleComplex k n) (i j : Fin n) (x : M.carrier) :
    M.theta i (M.xl j x) = M.xl j (M.theta i x) := by
  simp only [theta_apply, map_sub, M.xl_comm_apply i j, M.xl_xr_comm_apply j i]

theorem theta_xr (M : BimoduleComplex k n) (i j : Fin n) (x : M.carrier) :
    M.theta i (M.xr j x) = M.xr j (M.theta i x) := by
  simp only [theta_apply, map_sub, M.xr_comm_apply i j, M.xl_xr_comm_apply i j]

theorem theta_d (M : BimoduleComplex k n) (i : Fin n) (x : M.carrier) :
    M.theta i (M.d x) = M.d (M.theta i x) := by
  simp only [theta_apply, map_sub, M.d_xl_apply, M.d_xr_apply]

section QuotLast

variable (P : BimoduleComplex k (n + 1))

/-- The image of the operator `m ↦ x m - m x` of the last variable. -/
def lastRange : Submodule k P.carrier :=
  LinearMap.range (P.theta (Fin.last n))

theorem lastRange_le_comap (T : P.carrier →ₗ[k] P.carrier)
    (hT : ∀ x, T (P.theta (Fin.last n) x) = P.theta (Fin.last n) (T x)) :
    P.lastRange ≤ P.lastRange.comap T := by
  rintro _ ⟨x, rfl⟩
  exact ⟨T x, (hT x).symm⟩

/-- The projection onto a piece carries the operator of the last variable to itself, with the
degree shifted by two. -/
theorem proj_theta_last (a b : ℤ) (x : P.carrier) :
    Internal.proj (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal (a + 2, b)
        (P.theta (Fin.last n) x) =
      P.theta (Fin.last n)
        (Internal.proj (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal (a, b) x) := by
  refine Internal.induction_of_isInternal (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal
    (motive := fun x => Internal.proj (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal (a + 2, b)
        (P.theta (Fin.last n) x) =
      P.theta (Fin.last n)
        (Internal.proj (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal (a, b) x)) ?_ ?_ ?_ x
  · simp
  · rintro ⟨a', b'⟩ x hx
    have h : P.theta (Fin.last n) x ∈ (fun p : ℤ × ℤ => P.piece p.1 p.2) (a' + 2, b') :=
      P.theta_mem (Fin.last n) hx
    by_cases hc : (a, b) = (a', b')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
      rw [Internal.proj_of_mem (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal
          (i := (a + 2, b)) h,
        Internal.proj_of_mem (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal (i := (a, b)) hx]
    · have hc' : ((a + 2, b) : ℤ × ℤ) ≠ (a' + 2, b') := fun h' => hc (by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h'
        rw [add_left_inj] at h1
        rw [h1, h2])
      rw [Internal.proj_of_mem_ne (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal hc' h,
        Internal.proj_of_mem_ne (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal hc
          (j := (a', b')) hx, map_zero]
  · intro v w hv hw
    rw [map_add, map_add, hv, hw, map_add, map_add]

theorem proj_mem_lastRange (c : ℤ × ℤ) (v : P.carrier) (hv : v ∈ P.lastRange) :
    Internal.proj (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal c v ∈ P.lastRange := by
  obtain ⟨x, rfl⟩ := hv
  obtain ⟨a, b⟩ := c
  have h := P.proj_theta_last (a - 2) b x
  rw [sub_add_cancel] at h
  rw [h]
  exact ⟨_, rfl⟩

/-- A homogeneous element of the image of the operator of the last variable is the image of a
homogeneous element. -/
theorem exists_mem_piece_theta_last_eq {a b : ℤ} {w : P.carrier} (hw : w ∈ P.piece (a + 2) b)
    (hr : w ∈ P.lastRange) : ∃ y ∈ P.piece a b, P.theta (Fin.last n) y = w := by
  obtain ⟨x, rfl⟩ := hr
  refine ⟨Internal.proj (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal (a, b) x,
    Internal.proj_mem (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal (a, b) x, ?_⟩
  have h := P.proj_theta_last a b x
  rw [Internal.proj_of_mem (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal (i := (a + 2, b))
    hw] at h
  exact h.symm

/-- The quotient of a complex of graded bimodules over the polynomial ring in `n + 1` variables
by the image of the operator `m ↦ x m - m x` of the last variable: a complex of graded
bimodules over the polynomial ring in the first `n` variables. -/
def quotLast : BimoduleComplex k n where
  carrier := P.carrier ⧸ P.lastRange
  xl i := P.lastRange.mapQ P.lastRange (P.xl i.castSucc)
    (P.lastRange_le_comap _ fun x => (P.theta_xl _ _ x).symm)
  xr i := P.lastRange.mapQ P.lastRange (P.xr i.castSucc)
    (P.lastRange_le_comap _ fun x => (P.theta_xr _ _ x).symm)
  xl_comm i j := by
    apply Submodule.linearMap_qext
    ext x
    simp [P.xl_comm_apply i.castSucc j.castSucc]
  xr_comm i j := by
    apply Submodule.linearMap_qext
    ext x
    simp [P.xr_comm_apply i.castSucc j.castSucc]
  xl_xr_comm i j := by
    apply Submodule.linearMap_qext
    ext x
    simp [P.xl_xr_comm_apply i.castSucc j.castSucc]
  piece a b := (P.piece a b).map P.lastRange.mkQ
  isInternal := Internal.isInternal_map (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal
    P.lastRange.mkQ (Submodule.mkQ_surjective _) (fun c v hv => by
      rw [Submodule.ker_mkQ] at hv ⊢
      exact P.proj_mem_lastRange c v hv)
  xl_mem i a b m hm := by
    obtain ⟨x, hx, rfl⟩ := hm
    exact ⟨P.xl i.castSucc x, P.xl_mem _ a b x hx, rfl⟩
  xr_mem i a b m hm := by
    obtain ⟨x, hx, rfl⟩ := hm
    exact ⟨P.xr i.castSucc x, P.xr_mem _ a b x hx, rfl⟩
  d := P.lastRange.mapQ P.lastRange P.d (P.lastRange_le_comap _ fun x => (P.theta_d _ x).symm)
  d_xl i := by
    apply Submodule.linearMap_qext
    ext x
    simp [P.d_xl_apply]
  d_xr i := by
    apply Submodule.linearMap_qext
    ext x
    simp [P.d_xr_apply]
  d_mem a b m hm := by
    obtain ⟨x, hx, rfl⟩ := hm
    exact ⟨P.d x, P.d_mem a b x hx, rfl⟩
  d_comp_d := by
    apply Submodule.linearMap_qext
    ext x
    simp [P.d_d_apply]

/-- The quotient map onto `P.quotLast`. -/
def quotLastMk : P.carrier →ₗ[k] P.quotLast.carrier :=
  P.lastRange.mkQ

theorem quotLastMk_surjective : Function.Surjective P.quotLastMk :=
  Submodule.mkQ_surjective _

theorem ker_quotLastMk : LinearMap.ker P.quotLastMk = P.lastRange :=
  Submodule.ker_mkQ _

theorem quotLastMk_eq_zero_iff {x : P.carrier} : P.quotLastMk x = 0 ↔ x ∈ P.lastRange :=
  Submodule.Quotient.mk_eq_zero _

theorem quotLastMk_theta_last (x : P.carrier) : P.quotLastMk (P.theta (Fin.last n) x) = 0 :=
  P.quotLastMk_eq_zero_iff.mpr ⟨x, rfl⟩

theorem quotLastMk_theta (i : Fin n) (x : P.carrier) :
    P.quotLastMk (P.theta i.castSucc x) = P.quotLast.theta i (P.quotLastMk x) := by
  rw [theta_apply, theta_apply, map_sub]
  rfl

theorem quotLastMk_d (x : P.carrier) : P.quotLastMk (P.d x) = P.quotLast.d (P.quotLastMk x) :=
  rfl

theorem quotLast_piece (a b : ℤ) : P.quotLast.piece a b = (P.piece a b).map P.quotLastMk :=
  rfl

/-- The linear map on `P.quotLast` induced by a linear map that vanishes on the image of the
operator of the last variable. -/
def quotLastLift {W : Type} [AddCommGroup W] [Module k W] (q : P.carrier →ₗ[k] W)
    (h : P.lastRange ≤ LinearMap.ker q) : P.quotLast.carrier →ₗ[k] W :=
  P.lastRange.liftQ q h

theorem quotLastLift_mk {W : Type} [AddCommGroup W] [Module k W] (q : P.carrier →ₗ[k] W)
    (h : P.lastRange ≤ LinearMap.ker q) (x : P.carrier) :
    P.quotLastLift q h (P.quotLastMk x) = q x :=
  rfl

theorem ker_quotLastLift {W : Type} [AddCommGroup W] [Module k W] (q : P.carrier →ₗ[k] W)
    (h : P.lastRange ≤ LinearMap.ker q) :
    LinearMap.ker (P.quotLastLift q h) = (LinearMap.ker q).map P.quotLastMk :=
  Submodule.ker_liftQ _ _ _

theorem quotLastLift_comp_mk {W : Type} [AddCommGroup W] [Module k W] (q : P.carrier →ₗ[k] W)
    (h : P.lastRange ≤ LinearMap.ker q) : P.quotLastLift q h ∘ₗ P.quotLastMk = q :=
  Submodule.liftQ_mkQ _ _ _

theorem koszulDiff_quotLastMk (g : Finset (Fin n) → P.carrier) (J : Finset (Fin n)) :
    koszulDiff P.quotLast.theta (fun J' => P.quotLastMk (g J')) J =
      P.quotLastMk (koszulDiff (fun i => P.theta i.castSucc) g J) := by
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul, quotLastMk_theta]

/-- The chain map from the Koszul complex of `P` to the Koszul complex of `P.quotLast`: the
restriction to the sets of indices without the last index, followed by the quotient map. -/
def quotLastHom : ChainHom P P.quotLast 0 0 0 where
  toFun := LinearMap.pi fun J => P.quotLastMk ∘ₗ LinearMap.proj (up J)
  mem i p b f hf := by
    rw [add_zero, add_zero, add_zero]
    rw [mem_koszulChains] at hf ⊢
    intro J
    refine ⟨fun hJ => ⟨f (up J), (hf (up J)).1 (by rw [card_up]; exact hJ), rfl⟩, fun hJ => ?_⟩
    show P.quotLastMk (f (up J)) = 0
    rw [(hf (up J)).2 (by rw [card_up]; exact hJ), map_zero]
  comm f := by
    funext J
    show koszulDiff P.quotLast.theta (fun J' => P.quotLastMk (f (up J'))) J =
      P.quotLastMk (koszulDiff P.theta f (up J))
    rw [koszulDiff_up, map_add, map_zsmul, quotLastMk_theta_last, smul_zero, add_zero,
      koszulDiff_quotLastMk]

end QuotLast

section CLA

variable (P : BimoduleComplex k (n + 1))

theorem exists_lift_koszulChains {i p b : ℤ} {g : Finset (Fin n) → P.quotLast.carrier}
    (hg : g ∈ P.quotLast.koszulChains i p b) :
    ∃ f₀ : Finset (Fin n) → P.carrier,
      (∀ J : Finset (Fin n), ((J.card : ℤ) = i → f₀ J ∈ P.piece p b) ∧
        ((J.card : ℤ) ≠ i → f₀ J = 0)) ∧ ∀ J, P.quotLastMk (f₀ J) = g J := by
  rw [mem_koszulChains] at hg
  have h : ∀ J : Finset (Fin n), ∃ y : P.carrier,
      (((J.card : ℤ) = i → y ∈ P.piece p b) ∧ ((J.card : ℤ) ≠ i → y = 0)) ∧
        P.quotLastMk y = g J := by
    intro J
    by_cases hJ : (J.card : ℤ) = i
    · obtain ⟨y, hy, hyg⟩ := (hg J).1 hJ
      exact ⟨y, ⟨fun _ => hy, fun h => absurd hJ h⟩, hyg⟩
    · exact ⟨0, ⟨fun h => absurd h hJ, fun _ => rfl⟩, by rw [map_zero, (hg J).2 hJ]⟩
  choose f₀ hf₀ using h
  exact ⟨f₀, fun J => (hf₀ J).1, fun J => (hf₀ J).2⟩

theorem koszulDiff_castSucc_mem {i p b : ℤ} {f₀ : Finset (Fin n) → P.carrier}
    (hf₀ : ∀ J : Finset (Fin n), ((J.card : ℤ) = i → f₀ J ∈ P.piece p b) ∧
      ((J.card : ℤ) ≠ i → f₀ J = 0)) (J : Finset (Fin n)) :
    koszulDiff (fun j => P.theta j.castSucc) f₀ J ∈ P.piece (p + 2) b ∧
      ((J.card : ℤ) + 1 ≠ i → koszulDiff (fun j => P.theta j.castSucc) f₀ J = 0) := by
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · refine Submodule.sum_mem _ fun j _ => zsmul_mem ?_ _
    by_cases h : ((insert j J).card : ℤ) = i
    · exact P.theta_mem _ ((hf₀ _).1 h)
    · rw [(hf₀ _).2 h, map_zero]
      exact zero_mem _
  · intro hJ
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [(hf₀ _).2 (by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hj)]
      push_cast
      exact hJ), map_zero, smul_zero]

theorem quotLastHom_bijective (h : Function.Injective (P.theta (Fin.last n))) (i p b : ℤ)
    {i' p' b' : ℤ} (hi : i + 0 = i') (hp : p + 0 = p') (hb : b + 0 = b') :
    Function.Bijective (P.quotLastHom.hom i p b hi hp hb) := by
  obtain rfl : i = i' := by rw [← hi, add_zero]
  obtain rfl : p = p' := by rw [← hp, add_zero]
  obtain rfl : b = b' := by rw [← hb, add_zero]
  have hcomm : ∀ i j : Fin n, P.theta i.castSucc ∘ₗ P.theta j.castSucc =
      P.theta j.castSucc ∘ₗ P.theta i.castSucc :=
    fun i j => LinearMap.ext fun x => P.theta_comm_apply _ _ x
  have hτ : ∀ i : Fin n, P.theta (Fin.last n) ∘ₗ P.theta i.castSucc =
      P.theta i.castSucc ∘ₗ P.theta (Fin.last n) :=
    fun i => LinearMap.ext fun x => P.theta_comm_apply _ _ x
  have hsq : ∀ c : ℕ, ((-1 : ℤ) ^ c) * ((-1 : ℤ) ^ c) = 1 := fun c => by
    rw [← mul_pow]
    simp
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨x, rfl⟩ := hochschildHomology.mk_surjective P i p b z
    rw [ChainHom.hom_mk, hochschildHomology.mk_eq_zero_iff] at hz
    rw [hochschildHomology.mk_eq_zero_iff]
    obtain ⟨g', hg', hgx⟩ := hz
    obtain ⟨h₀, hh₀, hh₀g⟩ := P.exists_lift_koszulChains hg'
    have hx := P.mem_koszulChains.mp (Submodule.mem_inf.mp x.2).1
    have hxc : P.hochschildDiff x = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp x.2).2
    have key : ∀ J : Finset (Fin n), ∃ y : P.carrier,
        (((J.card : ℤ) = i → y ∈ P.piece (p - 2) b) ∧ ((J.card : ℤ) ≠ i → y = 0)) ∧
          P.theta (Fin.last n) y =
            (x : Finset (Fin (n + 1)) → P.carrier) (up J) -
              koszulDiff (fun j => P.theta j.castSucc) h₀ J := by
      intro J
      have hmem : (x : Finset (Fin (n + 1)) → P.carrier) (up J) -
          koszulDiff (fun j => P.theta j.castSucc) h₀ J ∈ P.lastRange := by
        rw [← P.quotLastMk_eq_zero_iff, map_sub, ← P.koszulDiff_quotLastMk, sub_eq_zero,
          show (fun J' => P.quotLastMk (h₀ J')) = g' from funext hh₀g]
        exact (congrFun hgx J).symm
      by_cases hJ : (J.card : ℤ) = i
      · have hdeg : (x : Finset (Fin (n + 1)) → P.carrier) (up J) -
            koszulDiff (fun j => P.theta j.castSucc) h₀ J ∈ P.piece (p - 2 + 2) b := by
          refine sub_mem ?_ (P.koszulDiff_castSucc_mem hh₀ J).1
          rw [sub_add_cancel]
          exact (hx (up J)).1 (by rw [card_up]; exact hJ)
        obtain ⟨y, hy, hyw⟩ := P.exists_mem_piece_theta_last_eq hdeg hmem
        exact ⟨y, ⟨fun _ => hy, fun h' => absurd hJ h'⟩, hyw⟩
      · refine ⟨0, ⟨fun h' => absurd h' hJ, fun _ => rfl⟩, ?_⟩
        rw [map_zero, (hx (up J)).2 (by rw [card_up]; exact hJ),
          (P.koszulDiff_castSucc_mem hh₀ J).2 (fun h' => hJ (by omega)), sub_zero]
    choose y hy hyθ using key
    refine ⟨join h₀ (fun J => ((-1 : ℤ) ^ J.card) • y J), ?_, ?_⟩
    · show join h₀ (fun J => ((-1 : ℤ) ^ J.card) • y J) ∈ P.koszulChains (i + 1) (p - 2) b
      rw [mem_koszulChains]
      intro S
      by_cases hS : Fin.last n ∈ S
      · rw [← upLast_down hS, join_upLast, card_upLast]
        push_cast
        exact ⟨fun hc => zsmul_mem ((hy _).1 (by omega)) _,
          fun hc => by rw [(hy _).2 (fun h' => hc (by omega)), smul_zero]⟩
      · rw [← up_down hS, join_up, card_up]
        exact hh₀ _
    · refine funext_split (fun J => ?_) (fun J => ?_)
      · show koszulDiff P.theta _ (up J) = _
        rw [koszulDiff_up]
        simp only [join_up, join_upLast]
        rw [map_zsmul, smul_smul, hsq, one_smul, hyθ]
        abel
      · show koszulDiff P.theta _ (upLast J) = _
        rw [koszulDiff_upLast]
        simp only [join_upLast]
        rw [koszulDiff_sign]
        have h1 := congrFun hxc (up J)
        rw [hochschildDiff_eq, koszulDiff_up] at h1
        have h2 : (fun J' => (x : Finset (Fin (n + 1)) → P.carrier) (up J')) =
            koszulDiff (fun j => P.theta j.castSucc) h₀ +
              (P.theta (Fin.last n)).compLeft (Finset (Fin n)) y := by
          funext J'
          show _ = _ + P.theta (Fin.last n) (y J')
          rw [hyθ]
          abel
        rw [h2, map_add, koszulDiff_koszulDiff _ hcomm, zero_add, koszulDiff_compLeft _ _ hτ,
          Pi.zero_apply] at h1
        have h3 : P.theta (Fin.last n) (koszulDiff (fun j => P.theta j.castSucc) y J +
            ((-1 : ℤ) ^ J.card) • (x : Finset (Fin (n + 1)) → P.carrier) (upLast J)) = 0 := by
          rw [map_add, map_zsmul]
          exact h1
        have h4 := h (h3.trans (map_zero _).symm)
        rw [eq_neg_of_add_eq_zero_left h4, pow_succ, smul_neg, smul_smul, mul_assoc,
          mul_comm (-1 : ℤ), ← mul_assoc, hsq]
        simp
  · intro z'
    obtain ⟨g, rfl⟩ := hochschildHomology.mk_surjective P.quotLast i p b z'
    have hg := (Submodule.mem_inf.mp g.2).1
    have hgc : P.quotLast.hochschildDiff g = 0 :=
      LinearMap.mem_ker.mp (Submodule.mem_inf.mp g.2).2
    obtain ⟨f₀, hf₀, hf₀g⟩ := P.exists_lift_koszulChains hg
    have key : ∀ J : Finset (Fin n), ∃ y : P.carrier,
        (((J.card : ℤ) + 1 = i → y ∈ P.piece p b) ∧ ((J.card : ℤ) + 1 ≠ i → y = 0)) ∧
          P.theta (Fin.last n) y = koszulDiff (fun j => P.theta j.castSucc) f₀ J := by
      intro J
      have hmem : koszulDiff (fun j => P.theta j.castSucc) f₀ J ∈ P.lastRange := by
        rw [← P.quotLastMk_eq_zero_iff, ← P.koszulDiff_quotLastMk,
          show (fun J' => P.quotLastMk (f₀ J')) = g from funext hf₀g]
        exact congrFun hgc J
      by_cases hJ : (J.card : ℤ) + 1 = i
      · obtain ⟨y, hy, hyw⟩ :=
          P.exists_mem_piece_theta_last_eq (P.koszulDiff_castSucc_mem hf₀ J).1 hmem
        exact ⟨y, ⟨fun _ => hy, fun h' => absurd hJ h'⟩, hyw⟩
      · exact ⟨0, ⟨fun h' => absurd h' hJ, fun _ => rfl⟩, by
          rw [map_zero, (P.koszulDiff_castSucc_mem hf₀ J).2 hJ]⟩
    choose y hy hyθ using key
    have hy0 : ∀ J, koszulDiff (fun j => P.theta j.castSucc) y J = 0 := fun J => by
      apply h
      rw [map_zero]
      have h1 : koszulDiff (fun j => P.theta j.castSucc) f₀ =
          (P.theta (Fin.last n)).compLeft (Finset (Fin n)) y := funext fun J' => (hyθ J').symm
      have h2 := congrFun (koszulDiff_koszulDiff _ hcomm f₀) J
      rw [h1, koszulDiff_compLeft _ _ hτ] at h2
      exact h2
    have hfmem : join f₀ (fun J => -(((-1 : ℤ) ^ J.card) • y J)) ∈ P.koszulChains i p b := by
      rw [mem_koszulChains]
      intro S
      by_cases hS : Fin.last n ∈ S
      · rw [← upLast_down hS, join_upLast, card_upLast]
        push_cast
        exact ⟨fun hc => neg_mem (zsmul_mem ((hy _).1 hc) _),
          fun hc => by rw [(hy _).2 hc, smul_zero, neg_zero]⟩
      · rw [← up_down hS, join_up, card_up]
        exact hf₀ _
    have hfc : P.hochschildDiff (join f₀ (fun J => -(((-1 : ℤ) ^ J.card) • y J))) = 0 := by
      refine funext_split (fun J => ?_) (fun J => ?_)
      · show koszulDiff P.theta _ (up J) = 0
        rw [koszulDiff_up]
        simp only [join_up, join_upLast]
        rw [map_neg, map_zsmul, smul_neg, smul_smul, hsq, one_smul, hyθ, add_neg_cancel]
      · show koszulDiff P.theta _ (upLast J) = 0
        rw [koszulDiff_upLast]
        simp only [join_upLast]
        have h1 : (fun J' => -(((-1 : ℤ) ^ J'.card) • y J')) =
            -(fun J' => ((-1 : ℤ) ^ J'.card) • y J') := rfl
        rw [h1, map_neg, Pi.neg_apply, koszulDiff_sign, hy0, smul_zero, neg_zero]
    refine ⟨hochschildHomology.mk P i p b
      ⟨_, Submodule.mem_inf.mpr ⟨hfmem, LinearMap.mem_ker.mpr hfc⟩⟩, ?_⟩
    rw [ChainHom.hom_mk]
    congr 1
    apply Subtype.ext
    funext J
    show P.quotLastMk (join f₀ (fun J => -(((-1 : ℤ) ^ J.card) • y J)) (up J)) = _
    rw [join_up, hf₀g]

/-- If the operator `m ↦ x m - m x` of the last variable is injective on a complex of graded
bimodules, then the complex has the same triply graded homology as its quotient by the image
of this operator, a complex of graded bimodules in one variable less. -/
theorem tripleHomology_quotLast (h : Function.Injective (P.theta (Fin.last n))) (i p b : ℤ) :
    Nonempty (tripleHomology P i p b ≃ₗ[k] tripleHomology P.quotLast i p b) := by
  have key := tripleHomology_equiv_of_bijective P.quotLastHom 1
    (fun f => by
      rw [Units.val_one, one_smul]
      rfl)
    (fun i p b _ _ _ hi hp hb => P.quotLastHom_bijective h i p b hi hp hb) i p b
    (add_zero i) (add_zero p) (add_zero b)
  exact key

end CLA

section Regular

/-- A linear map that intertwines two families of endomorphisms intertwines their Koszul
differentials. -/
theorem koszulDiff_comp {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (θ : Fin n → V →ₗ[k] V) (θ' : Fin n → W →ₗ[k] W) (g : V →ₗ[k] W)
    (hg : ∀ i x, g (θ i x) = θ' i (g x)) (f : Finset (Fin n) → V) (J : Finset (Fin n)) :
    koszulDiff θ' (fun J' => g (f J')) J = g (koszulDiff θ f J) := by
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul, hg]

/-- The chain map between Koszul complexes induced by a linear map that intertwines the
operators `m ↦ x_i m - m x_i` and preserves the pieces. -/
def ChainHom.ofLinearMap {P Q : BimoduleComplex k n} (g : P.carrier →ₗ[k] Q.carrier)
    (hθ : ∀ i x, g (P.theta i x) = Q.theta i (g x))
    (hpiece : ∀ a b, ∀ x ∈ P.piece a b, g x ∈ Q.piece a b) : ChainHom P Q 0 0 0 where
  toFun := g.compLeft (Finset (Fin n))
  mem i p b f hf := by
    rw [add_zero, add_zero, add_zero]
    rw [mem_koszulChains] at hf ⊢
    intro I
    refine ⟨fun hI => hpiece _ _ _ ((hf I).1 hI), fun hI => ?_⟩
    simp [(hf I).2 hI]
  comm f := funext fun J => koszulDiff_comp _ _ g hθ f J

/-- A linear equivalence that intertwines the operators `m ↦ x_i m - m x_i` and the
differentials and preserves the pieces induces isomorphisms on triply graded homology. -/
theorem tripleHomology_equiv_of_linearEquiv {P Q : BimoduleComplex k n}
    (e : P.carrier ≃ₗ[k] Q.carrier) (hθ : ∀ i x, e (P.theta i x) = Q.theta i (e x))
    (hd : ∀ x, e (P.d x) = Q.d (e x))
    (hpiece : ∀ a b, (P.piece a b).map e.toLinearMap = Q.piece a b) (i p b : ℤ) :
    Nonempty (tripleHomology P i p b ≃ₗ[k] tripleHomology Q i p b) := by
  have h0 : ∀ (X : BimoduleComplex k n) (i p b : ℤ) (x : Finset (Fin n) → X.carrier),
      x ∈ X.koszulChains i p b →
        (0 : (Finset (Fin n) → X.carrier) →ₗ[k] _) x ∈ X.koszulChains (i + 1) (p - 2) b :=
    fun X i p b x _ => by
      rw [LinearMap.zero_apply]
      exact zero_mem _
  let Φ : ChainHom P Q 0 0 0 := ChainHom.ofLinearMap e.toLinearMap hθ (fun a b x hx => by
    rw [← hpiece]
    exact Submodule.mem_map_of_mem hx)
  let Ψ : ChainHom Q P 0 0 0 := ChainHom.ofLinearMap e.symm.toLinearMap
    (fun i y => by
      apply e.injective
      simp [hθ])
    (fun a b y hy => by
      rw [← hpiece] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      simpa using hx)
  refine tripleHomology_equiv_of_bijective Φ 1
    (fun f => by
      rw [Units.val_one, one_smul]
      funext I
      exact hd (f I))
    (fun i p b i' p' b' hi hp hb => ?_) i p b (add_zero i) (add_zero p) (add_zero b)
  refine Function.bijective_iff_has_inverse.mpr
    ⟨Ψ.hom i' p' b' (by omega) (by omega) (by omega), fun z => ?_, fun z => ?_⟩
  · exact Φ.hom_hom_eq Ψ 0 (h0 P) (fun f => by
      rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero, sub_eq_zero]
      funext I
      exact e.symm_apply_apply (f I)) i p b hi hp hb _ _ _ z
  · exact Ψ.hom_hom_eq Φ 0 (h0 Q) (fun f => by
      rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero, sub_eq_zero]
      funext I
      exact e.apply_symm_apply (f I)) i' p' b' _ _ _ hi hp hb z

theorem map_quotLastMk_range_theta_castSucc (P : BimoduleComplex k (n + 1)) (t : Fin n) :
    (LinearMap.range (P.theta t.castSucc)).map P.quotLastMk =
      LinearMap.range (P.quotLast.theta t) := by
  rw [← LinearMap.range_comp]
  have h : P.quotLastMk ∘ₗ P.theta t.castSucc = P.quotLast.theta t ∘ₗ P.quotLastMk :=
    LinearMap.ext fun x => P.quotLastMk_theta t x
  rw [h, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr P.quotLastMk_surjective)]

theorem map_quotLastMk_range_theta_last (P : BimoduleComplex k (n + 1)) :
    (LinearMap.range (P.theta (Fin.last n))).map P.quotLastMk = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  rw [Submodule.mem_bot]
  exact P.quotLastMk_theta_last x

/-- Let `P` be a complex of graded bimodules over the polynomial ring in `n + m` variables and
`Q` a complex over the polynomial ring in the first `n` variables that is the quotient of `P`
by the images of the operators `m ↦ x m - m x` of the last `m` variables.  If these operators
form a regular sequence on `P`, each one being injective modulo the images of the later ones,
then `P` and `Q` have the same triply graded homology. -/
theorem tripleHomology_equiv_of_regular {m : ℕ} (P : BimoduleComplex k (n + m))
    (Q : BimoduleComplex k n) (q : P.carrier →ₗ[k] Q.carrier) (hq : Function.Surjective q)
    (hker : LinearMap.ker q = ⨆ s : Fin m, LinearMap.range (P.theta (Fin.natAdd n s)))
    (hθ : ∀ i x, q (P.theta (Fin.castAdd m i) x) = Q.theta i (q x))
    (hd : ∀ x, q (P.d x) = Q.d (q x))
    (hpiece : ∀ a b, (P.piece a b).map q = Q.piece a b)
    (hreg : ∀ (j : Fin m) (g : P.carrier),
      P.theta (Fin.natAdd n j) g ∈
        (⨆ s ∈ Finset.Ioi j, LinearMap.range (P.theta (Fin.natAdd n s))) →
      g ∈ ⨆ s ∈ Finset.Ioi j, LinearMap.range (P.theta (Fin.natAdd n s)))
    (i p b : ℤ) :
    Nonempty (tripleHomology P i p b ≃ₗ[k] tripleHomology Q i p b) := by
  induction m with
  | zero =>
    have hinj : Function.Injective q := by
      rw [← LinearMap.ker_eq_bot, hker]
      simp
    exact tripleHomology_equiv_of_linearEquiv (P := P) (LinearEquiv.ofBijective q ⟨hinj, hq⟩)
      (fun i x => hθ i x) hd hpiece i p b
  | succ m ih =>
    have hIoi : Finset.Ioi (Fin.last m) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun s hs =>
        absurd (Finset.mem_Ioi.mp hs) (not_lt.mpr (Fin.le_last s))
    have hinj : Function.Injective (P.theta (Fin.last (n + m))) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro g hg
      have h1 := hreg (Fin.last m) g (by
        rw [show P.theta (Fin.natAdd n (Fin.last m)) g = 0 from hg]
        exact zero_mem _)
      rw [hIoi] at h1
      simpa using h1
    obtain ⟨e₁⟩ := P.tripleHomology_quotLast hinj i p b
    have hle : P.lastRange ≤ LinearMap.ker q := by
      rw [hker]
      exact le_iSup (fun s => LinearMap.range (P.theta (Fin.natAdd n s))) (Fin.last m)
    have hmk : ∀ x, P.quotLastLift q hle (P.quotLastMk x) = q x := P.quotLastLift_mk q hle
    have hmapR : ∀ s : Fin m,
        (LinearMap.range (P.theta (Fin.natAdd n s.castSucc))).map P.quotLastMk =
          LinearMap.range (P.quotLast.theta (Fin.natAdd n s)) :=
      fun s => P.map_quotLastMk_range_theta_castSucc (Fin.natAdd n s)
    have hmapL : (LinearMap.range (P.theta (Fin.natAdd n (Fin.last m)))).map P.quotLastMk = ⊥ :=
      P.map_quotLastMk_range_theta_last
    suffices h2 : Nonempty (tripleHomology P.quotLast i p b ≃ₗ[k] tripleHomology Q i p b) by
      obtain ⟨e₂⟩ := h2
      exact ⟨e₁.trans e₂⟩
    refine ih P.quotLast (P.quotLastLift q hle) ?_ ?_ ?_ ?_ ?_ ?_
    · intro y
      obtain ⟨x, rfl⟩ := hq y
      exact ⟨P.quotLastMk x, hmk x⟩
    · rw [ker_quotLastLift, hker, Submodule.map_iSup]
      refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun s => ?_)
      · refine Fin.lastCases ?_ (fun s' => ?_) s
        · exact hmapL.le.trans bot_le
        · exact (hmapR s').le.trans
            (le_iSup (fun s => LinearMap.range (P.quotLast.theta (Fin.natAdd n s))) s')
      · exact (hmapR s).ge.trans (le_iSup
          (fun s => (LinearMap.range (P.theta (Fin.natAdd n s))).map P.quotLastMk) s.castSucc)
    · intro t z
      obtain ⟨x, rfl⟩ := P.quotLastMk_surjective z
      rw [hmk]
      have h1 := P.quotLastMk_theta (Fin.castAdd m t) x
      rw [← h1, hmk]
      exact hθ t x
    · intro z
      obtain ⟨x, rfl⟩ := P.quotLastMk_surjective z
      rw [← P.quotLastMk_d, hmk, hmk]
      exact hd x
    · intro a b
      rw [quotLast_piece, ← Submodule.map_comp]
      rw [quotLastLift_comp_mk]
      exact hpiece a b
    · intro j z hz
      obtain ⟨x, rfl⟩ := P.quotLastMk_surjective z
      have hmap : (⨆ s ∈ Finset.Ioi j.castSucc,
          LinearMap.range (P.theta (Fin.natAdd n s))).map P.quotLastMk =
          ⨆ s ∈ Finset.Ioi j, LinearMap.range (P.quotLast.theta (Fin.natAdd n s)) := by
        simp only [Submodule.map_iSup]
        refine le_antisymm (iSup₂_le fun s hs => ?_) (iSup₂_le fun s hs => ?_)
        · revert hs
          refine Fin.lastCases ?_ (fun s' => ?_) s
          · intro _
            exact hmapL.le.trans bot_le
          · intro hs
            have hs' : s' ∈ Finset.Ioi j :=
              Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mp (Finset.mem_Ioi.mp hs))
            exact (hmapR s').le.trans (le_iSup₂
              (f := fun s (_ : s ∈ Finset.Ioi j) =>
                LinearMap.range (P.quotLast.theta (Fin.natAdd n s))) s' hs')
        · have hs' : s.castSucc ∈ Finset.Ioi j.castSucc :=
            Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Ioi.mp hs))
          exact (hmapR s).ge.trans (le_iSup₂
            (f := fun s (_ : s ∈ Finset.Ioi j.castSucc) =>
              (LinearMap.range (P.theta (Fin.natAdd n s))).map P.quotLastMk) s.castSucc hs')
      have hge : LinearMap.ker P.quotLastMk ≤ ⨆ s ∈ Finset.Ioi j.castSucc,
          LinearMap.range (P.theta (Fin.natAdd n s)) := by
        rw [ker_quotLastMk]
        exact le_iSup₂ (f := fun s (_ : s ∈ Finset.Ioi j.castSucc) =>
          LinearMap.range (P.theta (Fin.natAdd n s))) (Fin.last m)
          (Finset.mem_Ioi.mpr (Fin.castSucc_lt_last j))
      have hiff : ∀ x : P.carrier,
          P.quotLastMk x ∈ (⨆ s ∈ Finset.Ioi j,
            LinearMap.range (P.quotLast.theta (Fin.natAdd n s))) ↔
          x ∈ ⨆ s ∈ Finset.Ioi j.castSucc, LinearMap.range (P.theta (Fin.natAdd n s)) := by
        intro x
        rw [← hmap, ← Submodule.mem_comap, Submodule.comap_map_eq, sup_eq_left.mpr hge]
      rw [hiff]
      refine hreg j.castSucc x ?_
      rw [← hiff]
      have h1 : P.quotLastMk (P.theta (Fin.natAdd n j.castSucc) x) =
          P.quotLast.theta (Fin.natAdd n j) (P.quotLastMk x) :=
        P.quotLastMk_theta (Fin.natAdd n j) x
      rw [h1]
      exact hz

end Regular

end BimoduleComplex

end Soergel
