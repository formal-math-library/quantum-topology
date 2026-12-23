import Canon.Lemmas.Soergel.Rasmussen.LastRow

/-!
# Koszul chains with and without the last variable

A Koszul chain over `n + 1` variables is a family indexed by the sets of variables; the sets
with the last variable and the sets without it are both in bijection with the sets of the first
`n` variables.  For a linear map `ι` of coefficients, `Soergel.BimoduleComplex.lastIncl ι`
carries a chain over `n` variables to the chain over `n + 1` variables that is `ι` of it at the
sets with the last variable and zero at the others; for a linear map `π` of coefficients,
`Soergel.BimoduleComplex.lastRestrict π` carries a chain over `n + 1` variables to `π` of its
values at the sets without the last variable.

If the map of coefficients intertwines the operators of the first `n` variables, the two maps
commute with the exterior multiplications: `koszulWedge_lastIncl`, `koszulWedge_lastRestrict`,
and for the operators `π_i` of two complexes of bimodules `dMinus_lastIncl`,
`dMinus_lastRestrict`.  If it commutes with the differentials of the complexes, the restriction
commutes with the signed differentials (`vertSigned_lastRestrict`), and the inclusion
anticommutes with them (`vertSigned_lastIncl`): a set with the last variable has one more
element.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Raw

variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Extension of chains over `n` variables to chains over `n + 1` variables: `ι` at the sets
with the last variable, zero at the others. -/
def lastIncl (ι : V →ₗ[k] W) : (Finset (Fin n) → V) →ₗ[k] (Finset (Fin (n + 1)) → W) :=
  LinearMap.pi fun S => if Fin.last n ∈ S then ι ∘ₗ LinearMap.proj (down S) else 0

/-- Restriction of chains over `n + 1` variables to the sets without the last variable,
followed by `π`. -/
def lastRestrict (π : W →ₗ[k] V) : (Finset (Fin (n + 1)) → W) →ₗ[k] (Finset (Fin n) → V) :=
  LinearMap.pi fun J => π ∘ₗ LinearMap.proj (up J)

/-- The extension of a chain is the chain with the values zero at the sets without the last
variable and `ι` of the chain at the sets with it. -/
theorem lastIncl_eq_join (ι : V →ₗ[k] W) (f : Finset (Fin n) → V) :
    lastIncl ι f = join (fun _ => (0 : W)) fun J => ι (f J) := by
  funext S
  show (if Fin.last n ∈ S then ι ∘ₗ LinearMap.proj (down S) else 0) f = _
  rw [join]
  split_ifs <;> rfl

/-- The extension of a chain vanishes at the sets without the last variable. -/
theorem lastIncl_apply_up (ι : V →ₗ[k] W) (f : Finset (Fin n) → V) (J : Finset (Fin n)) :
    lastIncl ι f (up J) = 0 := by
  rw [lastIncl_eq_join, join_up]

/-- The value of the extension of a chain at a set with the last variable. -/
theorem lastIncl_apply_upLast (ι : V →ₗ[k] W) (f : Finset (Fin n) → V) (J : Finset (Fin n)) :
    lastIncl ι f (upLast J) = ι (f J) := by
  rw [lastIncl_eq_join, join_upLast]

/-- The value of the restriction of a chain at a set of variables. -/
theorem lastRestrict_apply (π : W →ₗ[k] V) (f : Finset (Fin (n + 1)) → W)
    (J : Finset (Fin n)) : lastRestrict π f J = π (f (up J)) :=
  rfl

/-- The extension of chains along a map that intertwines the operators of the first variables
commutes with the exterior multiplications. -/
theorem koszulWedge_lastIncl (ρ : Fin n → V →ₗ[k] V) (ρ' : Fin (n + 1) → W →ₗ[k] W)
    (ι : V →ₗ[k] W) (h : ∀ i v, ρ' i.castSucc (ι v) = ι (ρ i v)) (f : Finset (Fin n) → V) :
    koszulWedge ρ' (lastIncl ι f) = lastIncl ι (koszulWedge ρ f) := by
  rw [lastIncl_eq_join, lastIncl_eq_join]
  exact koszulWedge_join_zero ρ' ρ ι (fun i v => (h i v).symm) f

/-- The restriction of chains along a map that intertwines the operators of the first variables
commutes with the exterior multiplications. -/
theorem koszulWedge_lastRestrict (ρ : Fin n → V →ₗ[k] V) (ρ' : Fin (n + 1) → W →ₗ[k] W)
    (π : W →ₗ[k] V) (h : ∀ i w, π (ρ' i.castSucc w) = ρ i (π w))
    (f : Finset (Fin (n + 1)) → W) :
    koszulWedge ρ (lastRestrict π f) = lastRestrict π (koszulWedge ρ' f) :=
  funext fun J => koszulWedge_comp_up ρ' ρ π h f J

end Raw

/-- The extension of chains along a map that commutes with the multiplications by the first
variables commutes with the exterior multiplications by the operators `π_i`. -/
theorem dMinus_lastIncl (P : BimoduleComplex k (n + 1)) (C : BimoduleComplex k n)
    (ι : C.carrier →ₗ[k] P.carrier) (hxl : ∀ i c, P.xl i.castSucc (ι c) = ι (C.xl i c))
    (hxr : ∀ i c, P.xr i.castSucc (ι c) = ι (C.xr i c)) (N : ℕ)
    (f : Finset (Fin n) → C.carrier) :
    P.dMinus N (lastIncl ι f) = lastIncl ι (C.dMinus N f) := by
  refine koszulWedge_lastIncl (C.arcOp N) (P.arcOp N) ι (fun i c => ?_) f
  have hl : ∀ (j : ℕ) (c : C.carrier), (P.xl i.castSucc ^ j) (ι c) = ι ((C.xl i ^ j) c) :=
    fun j => LinearMap.congr_fun
      (Module.End.commute_pow_left_of_commute (LinearMap.ext (hxl i)) j)
  have hr : ∀ (j : ℕ) (c : C.carrier), (P.xr i.castSucc ^ j) (ι c) = ι ((C.xr i ^ j) c) :=
    fun j => LinearMap.congr_fun
      (Module.End.commute_pow_left_of_commute (LinearMap.ext (hxr i)) j)
  simp only [arcOp, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, hr, hl]

/-- The inclusion at the sets with the last variable anticommutes with the signed
differentials: a set with the last variable has one more element. -/
theorem vertSigned_lastIncl (P : BimoduleComplex k (n + 1)) (C : BimoduleComplex k n)
    (ι : C.carrier →ₗ[k] P.carrier) (hd : ∀ c, P.d (ι c) = ι (C.d c))
    (f : Finset (Fin n) → C.carrier) :
    P.vertSigned (lastIncl ι f) = -lastIncl ι (C.vertSigned f) := by
  refine funext_split (fun J => ?_) (fun J => ?_)
  · rw [vertSigned_apply, Pi.neg_apply, lastIncl_apply_up, lastIncl_apply_up, map_zero,
      smul_zero, neg_zero]
  · rw [vertSigned_apply, Pi.neg_apply, lastIncl_apply_upLast, lastIncl_apply_upLast,
      vertSigned_apply, card_upLast, hd, map_zsmul, pow_succ, mul_neg_one, neg_smul]

/-- The restriction of chains along a map that commutes with the multiplications by the first
variables commutes with the exterior multiplications by the operators `π_i`. -/
theorem dMinus_lastRestrict (P : BimoduleComplex k (n + 1)) (C : BimoduleComplex k n)
    (π : P.carrier →ₗ[k] C.carrier) (hxl : ∀ i x, π (P.xl i.castSucc x) = C.xl i (π x))
    (hxr : ∀ i x, π (P.xr i.castSucc x) = C.xr i (π x)) (N : ℕ)
    (f : Finset (Fin (n + 1)) → P.carrier) :
    C.dMinus N (lastRestrict π f) = lastRestrict π (P.dMinus N f) := by
  refine koszulWedge_lastRestrict (C.arcOp N) (P.arcOp N) π (fun i x => ?_) f
  have hl : ∀ (j : ℕ) (x : P.carrier), (C.xl i ^ j) (π x) = π ((P.xl i.castSucc ^ j) x) :=
    fun j => LinearMap.congr_fun
      (Module.End.commute_pow_left_of_commute (LinearMap.ext fun x => (hxl i x).symm) j)
  have hr : ∀ (j : ℕ) (x : P.carrier), (C.xr i ^ j) (π x) = π ((P.xr i.castSucc ^ j) x) :=
    fun j => LinearMap.congr_fun
      (Module.End.commute_pow_left_of_commute (LinearMap.ext fun x => (hxr i x).symm) j)
  simp only [arcOp, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, hr, hl]

/-- The restriction of chains along a map that commutes with the differentials commutes with
the signed differentials. -/
theorem vertSigned_lastRestrict (P : BimoduleComplex k (n + 1)) (C : BimoduleComplex k n)
    (π : P.carrier →ₗ[k] C.carrier) (hd : ∀ x, π (P.d x) = C.d (π x))
    (f : Finset (Fin (n + 1)) → P.carrier) :
    C.vertSigned (lastRestrict π f) = lastRestrict π (P.vertSigned f) := by
  funext J
  rw [vertSigned_apply, lastRestrict_apply, lastRestrict_apply, vertSigned_apply, map_zsmul,
    card_up, hd]

end BimoduleComplex

end Soergel
