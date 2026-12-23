import Canon.Lemmas.RepresentationTheory.CellAction.Cells
import Canon.Lemmas.RepresentationTheory.CellAction.Parts

/-!
# Single steps between cells

Three local criteria for the cell functor at a vertex of a twist at another letter: a letter
outside the support, which leads to a vertex one step further; the letter of the vertex one step
before along a simple edge; and a letter of the support that is not adjacent, where the twist is
negligible.
-/

open MvPolynomial

namespace CellAction

variable {k S : Type*} [Field k] [NeZero (2 : k)] [Fintype S] [DecidableEq S]
  {Ω : Weights k S} {V : Type*}

namespace Cells

variable {𝒞 : Cells Ω V} {M N : Type*} [AddCommGroup M] [Module (MvPolynomial S k) M]
  [AddCommGroup N] [Module (MvPolynomial S k) N] {v w : V} {t : S} {u : M →+ N} {x y : M}

/-- A negligible element has no coefficient under maps linear over the invariants of the letter
of the vertex. -/
theorem cellLin_eq_zero_of_negligible {m : M} (hm : 𝒞.Negligible v m) (g : M →+ 𝒞.CellRing v)
    (hg : Ω.IsInvLinear (𝒞.π v) g) : 𝒞.cellLin v (g m) = 0 := by
  have := hm (Ω.toLinear _ ((isInvLinear_cellDemazure v).comp hg))
  simp only [Weights.toLinear_apply, AddMonoidHom.coe_comp, Function.comp_apply, map_add,
    cellLin_cellDemazure, cellLin_smul, cellConst_cellDemazure, Weights.constCoeff_root,
    Weights.linCoeff_root, Ω.entry_self, zero_mul, zero_add] at this
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

/-- A multiple by a polynomial without constant and linear coefficient is negligible. -/
theorem negligible_smul {r : MvPolynomial S k} (h0 : constCoeff k r = 0)
    (h1 : linCoeff k (𝒞.π v) r = 0) (m : M) : 𝒞.Negligible v (r • m) := fun g => by
  rw [map_smul, cellLin_smul, h0, h1, zero_mul, zero_mul, add_zero]

variable (𝒞) in
/-- The map between the rings of two vertices with included ideals. -/
noncomputable def cellProj (v w : V) (h : 𝒞.ideal v ≤ 𝒞.ideal w) :
    𝒞.CellRing v →ₗ[MvPolynomial S k] 𝒞.CellRing w :=
  Submodule.mapQ _ _ LinearMap.id h

theorem cellProj_mk (h : 𝒞.ideal v ≤ 𝒞.ideal w) (p : MvPolynomial S k) :
    𝒞.cellProj v w h (𝒞.cellMk v p) = 𝒞.cellMk w p :=
  rfl

theorem cellConst_cellProj (h : 𝒞.ideal v ≤ 𝒞.ideal w) (q : 𝒞.CellRing v) :
    𝒞.cellConst w (𝒞.cellProj v w h q) = 𝒞.cellConst v q := by
  obtain ⟨p, rfl⟩ := 𝒞.cellMk_surjective v q
  rfl

/-! ### A step forward -/

variable (𝒞) in
/-- The map from the ring of `v` to that of `w` is defined, sending the even part to itself and
the root at the letter of `w` to `-r` times the sum of its neighbours. -/
def IsNext (v w : V) (r : k) : Prop :=
  ∀ f ∈ 𝒞.ideal v, Ω.evenPart (𝒞.π w) f - C r * Ω.nbrSum (𝒞.π w) * Ω.oddPart (𝒞.π w) f ∈
    𝒞.ideal w

/-- The section of the step forward. -/
theorem IsNext.isSolution_inv {r : k} (hnx : 𝒞.IsNext v w r) (h : Ω.IsTwist (𝒞.π w) u) {m : M}
    (hm : 𝒞.IsSolution w m) :
    𝒞.IsSolution v
      (u ((-(C r * Ω.nbrSum (𝒞.π w))) • m) + Ω.root (𝒞.π w) • u ((1 : MvPolynomial S k) • m)) := by
  intro f hf
  set t := 𝒞.π w
  refine (h.eqs (Ω.evenPart_add_root_mul_oddPart t f) (Ω.evenPart_invariant t f)
    (Ω.oddPart_invariant t f)).2 ⟨?_, ?_⟩
  · have hparts := Ω.parts_eq (r := Ω.root t * f)
      (a := Ω.root t * Ω.root t * Ω.oddPart t f) (b := Ω.evenPart t f)
      (by linear_combination Ω.root t * Ω.evenPart_add_root_mul_oddPart t f)
      (by rw [map_mul, Ω.root_sq_invariant, Ω.oddPart_invariant]) (Ω.evenPart_invariant t f)
    have h1 := hm _ (hnx _ (Ideal.mul_mem_left _ (Ω.root t) hf))
    rw [hparts.1, hparts.2] at h1
    rw [← h1]
    module
  · have h1 := hm _ (hnx f hf)
    rw [← h1]
    module

/-- The constant term under maps linear over the invariants vanishes on what is negligible one
step forward. -/
theorem IsNext.cellConst_eq_zero {r : k} (hnx : 𝒞.IsNext v w r) (hy : 𝒞.Negligible w y)
    (g : M →+ 𝒞.CellRing v) (hg : Ω.IsInvLinear (𝒞.π w) g) : 𝒞.cellConst v (g y) = 0 := by
  set t := 𝒞.π w with ht
  let lift : MvPolynomial S k →+ MvPolynomial S k :=
    { toFun := fun f => Ω.evenPart t f - C r * Ω.nbrSum t * Ω.oddPart t f
      map_zero' := by simp [Weights.evenPart, Weights.oddPart]
      map_add' := fun p q => by simp only [Weights.evenPart, Weights.oddPart, map_add]; ring }
  let ι : 𝒞.CellRing v →+ 𝒞.CellRing w :=
    QuotientAddGroup.map _ _ lift fun f hf => hnx f hf
  have hι : ∀ p, ι (𝒞.cellMk v p) = 𝒞.cellMk w (lift p) := fun p => rfl
  have hιg : Ω.IsInvLinear t (ι.comp g) := by
    refine Weights.IsInvLinear.comp (fun a ha q => ?_) hg
    obtain ⟨p, rfl⟩ := 𝒞.cellMk_surjective v q
    rw [smul_cellMk, hι, hι, smul_cellMk]
    congr 1
    obtain ⟨h1, h2⟩ := Ω.evenPart_mul t a p
    obtain ⟨ha1, ha2⟩ := Ω.parts_of_invariant ha
    simp only [lift, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h1, h2, ha1, ha2]
    ring
  have h1 := hy (Ω.toLinear _ hιg)
  simp only [Weights.toLinear_apply, AddMonoidHom.coe_comp, Function.comp_apply, map_add] at h1
  obtain ⟨a, ha⟩ := 𝒞.cellMk_surjective v (g y)
  obtain ⟨b, hb⟩ := 𝒞.cellMk_surjective v (g (Ω.root t • y))
  have hinv : ∀ p, linCoeff k t (lift p) = 0 := fun p => Ω.linCoeff_eq_zero_of_invariant (by
    simp [lift, map_sub, map_mul, Ω.evenPart_invariant, Ω.oddPart_invariant, Ω.refl_C,
      Ω.refl_nbrSum])
  have hconst : constCoeff k (lift a) = constCoeff k a := by
    conv_rhs => rw [← Ω.evenPart_add_root_mul_oddPart t a]
    simp [lift, map_sub, constCoeff_mul, Ω.constCoeff_nbrSum, Ω.constCoeff_root]
  rw [← ha, ← hb, hι, hι, smul_cellMk, cellLin_mk, cellLin_mk, ← ht, hinv, linCoeff_mul,
    Ω.constCoeff_root, zero_mul, Ω.linCoeff_root, Ω.entry_self, hconst, zero_add, zero_add] at h1
  rw [← ha, cellConst_mk]
  exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

/-- An element is negligible one step forward if it has no constant term under maps to the ring
before linear over the invariants. -/
theorem negligible_of_cellConst (hle : 𝒞.ideal w ≤ 𝒞.ideal v)
    (hy : ∀ g : M →+ 𝒞.CellRing v, Ω.IsInvLinear (𝒞.π w) g → 𝒞.cellConst v (g y) = 0) :
    𝒞.Negligible w y := fun g => by
  have := hy (((𝒞.cellProj w v hle).toAddMonoidHom).comp ((𝒞.cellDemazure w).comp g.toAddMonoidHom))
    (((Ω.isInvLinear_linearMap _ (𝒞.cellProj w v hle)).comp
      ((isInvLinear_cellDemazure w).comp (Ω.isInvLinear_linearMap _ g))))
  simpa [cellConst_cellProj, cellConst_cellDemazure] using this

/-- When the variable of the letter of the twist is in the ideal, the first coordinate follows
from the second. -/
theorem fst_eq_of_X_mem (h : Ω.IsTwist t u) (hX : (X t : MvPolynomial S k) ∈ 𝒞.ideal v)
    (he : 𝒞.IsSolution v (u x + Ω.root t • u y)) : x = -Ω.nbrSum t • y := by
  have h1 := ((h.eqs (a := C (2 : k)⁻¹ * Ω.nbrSum t) (b := C (2 : k)⁻¹) (r := X t)
    (by linear_combination
          (Ω.root_eq t) * (C (2 : k)⁻¹ : MvPolynomial S k) +
            X t * Weights.two_inv_mul (k := k) (S := S))
    (by rw [map_mul, Ω.refl_C, Ω.refl_nbrSum]) (Ω.refl_C t _)).1 (he _ hX)).2
  rw [mul_smul, ← smul_add] at h1
  have h2 := congrArg ((2 : MvPolynomial S k) • ·) h1
  simp only [smul_smul, mul_comm (2 : MvPolynomial S k), Weights.two_inv_mul, one_smul,
    smul_zero] at h2
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h2

/-- The coefficient of a twist at a letter with variable in the ideal. -/
theorem negligible_iff_of_X_mem (hne : 𝒞.π v ≠ t) (h : Ω.IsTwist t u)
    (hX : (X t : MvPolynomial S k) ∈ 𝒞.ideal v) (he : 𝒞.IsSolution v (u x + Ω.root t • u y)) :
    𝒞.Negligible v (u x + Ω.root t • u y) ↔
      ∀ g : M →+ 𝒞.CellRing v, Ω.IsInvLinear t g →
        Ω.entry (𝒞.π v) t * 𝒞.cellConst v (g y) = 0 := by
  rw [negligible_twist_iff h]
  refine forall₂_congr fun g hg => ?_
  rw [fst_eq_of_X_mem h hX he, hg _ (by rw [map_neg, Ω.refl_nbrSum]), map_add, cellLin_smul,
    cellLin_smul, map_neg, map_neg, Ω.constCoeff_nbrSum, Ω.linCoeff_nbrSum, if_neg hne,
    Ω.constCoeff_root, Ω.linCoeff_root, neg_zero, zero_mul, zero_add, zero_add, neg_neg, ← two_mul]
  exact ⟨fun h1 => (mul_eq_zero.1 h1).resolve_left two_ne_zero, fun h1 => by rw [h1, mul_zero]⟩

/-- A vertex whose ideal has parts in that of `v` takes the second coordinate as a solution. -/
theorem isSolution_snd_of_parts (h : Ω.IsTwist t u)
    (hw : ∀ f ∈ 𝒞.ideal w, Ω.evenPart t f ∈ 𝒞.ideal v ∧ Ω.oddPart t f ∈ 𝒞.ideal v)
    (he : 𝒞.IsSolution v (u x + Ω.root t • u y)) : 𝒞.IsSolution w y := fun f hf => by
  rw [← Ω.evenPart_add_root_mul_oddPart t f, add_smul, mul_smul,
    ((h.eqs_invariant (Ω.evenPart_invariant t f)).1 (he _ (hw f hf).1)).2,
    ((h.eqs_invariant (Ω.oddPart_invariant t f)).1 (he _ (hw f hf).2)).2, smul_zero, add_zero]

/-! ### A step back along a simple edge -/

variable (𝒞) in
/-- `w` is one step beyond `v` along a simple edge. -/
structure IsLeafStep (v w : V) : Prop where
  entry_fwd : Ω.entry (𝒞.π w) (𝒞.π v) = -1
  entry_back : Ω.entry (𝒞.π v) (𝒞.π w) = -1
  le : 𝒞.ideal w ≤ 𝒞.ideal v
  X_mem : (X (𝒞.π w) : MvPolynomial S k) ∈ 𝒞.ideal v
  rel_mem : (X (𝒞.π w) * (X (𝒞.π w) - X (𝒞.π v)) : MvPolynomial S k) ∈ 𝒞.ideal w
  inv_mem : ∀ f ∈ 𝒞.ideal v, Ω.refl (𝒞.π w) f = f → f ∈ 𝒞.ideal w

variable (hl : 𝒞.IsLeafStep v w)

include hl

theorem IsLeafStep.ne : 𝒞.π w ≠ 𝒞.π v := fun e => by
  have h := 𝒞.linCoeff_ideal v _ (e ▸ hl.X_mem)
  simp [linCoeff_X] at h

/-- The part of the transported element that survives one step back is killed by the new
variable. -/
theorem IsLeafStep.X_smul (h : Ω.IsTwist (𝒞.π v) u)
    (he : 𝒞.IsSolution w (u x + Ω.root (𝒞.π v) • u y)) :
    (X (𝒞.π w) : MvPolynomial S k) •
      ((2 * X (𝒞.π w) - Ω.nbrSum (𝒞.π v)) • y - x) = 0 := by
  set c := 𝒞.π w
  set s := 𝒞.π v
  have hc : Ω.refl s (X c) = X c := Ω.refl_X_of_ne hl.ne
  have h2 := Weights.two_inv_mul (k := k) (S := S)
  have h1 := ((h.eqs (a := X c * X c - C (2 : k)⁻¹ * X c * Ω.nbrSum s)
    (b := -(C (2 : k)⁻¹ * X c)) (r := X c * (X c - X s))
    (by linear_combination -(C (2 : k)⁻¹ * X c) * Ω.root_eq s - X c * X s * h2)
    (by simp only [map_sub, map_mul, hc, Ω.refl_C, Ω.refl_nbrSum])
    (by simp only [map_neg, map_mul, hc, Ω.refl_C])).1 (he _ hl.rel_mem)).2
  have h3 := congrArg ((2 : MvPolynomial S k) • ·) h1
  simp only [smul_add, smul_smul, smul_zero] at h3
  rw [← h3, smul_sub, smul_smul]
  have e1 : (2 : MvPolynomial S k) * (X c * X c - C (2 : k)⁻¹ * X c * Ω.nbrSum s) =
      X c * (2 * X c - Ω.nbrSum s) := by linear_combination -(X c * Ω.nbrSum s) * h2
  have e2 : (2 : MvPolynomial S k) * -(C (2 : k)⁻¹ * X c) = -X c := by
    linear_combination -X c * h2
  rw [e1, e2, neg_smul, add_comm, ← sub_eq_add_neg]

/-- The part of the transported element that survives one step back is a solution. -/
theorem IsLeafStep.isSolution_back (h : Ω.IsTwist (𝒞.π v) u)
    (he : 𝒞.IsSolution w (u x + Ω.root (𝒞.π v) • u y)) :
    𝒞.IsSolution v ((2 * X (𝒞.π w) - Ω.nbrSum (𝒞.π v)) • y - x) := by
  set c := 𝒞.π w with hc_def
  set s := 𝒞.π v with hs_def
  set z := (2 * X c - Ω.nbrSum s) • y - x with hz
  have hc : Ω.refl s (X c) = X c := Ω.refl_X_of_ne hl.ne
  have hXz := hl.X_smul h he
  rw [← hc_def, ← hs_def, ← hz] at hXz
  suffices key : ∀ i ∈ 𝒞.ideal v, Ω.refl s i = i → i • z = 0 by
    intro f hf
    have ho : Ω.oddPart s f ∈ 𝒞.ideal v := Ideal.mul_mem_left _ _ (𝒞.demazure_mem v f hf)
    have hev : Ω.evenPart s f ∈ 𝒞.ideal v := by
      rw [eq_sub_of_add_eq (Ω.evenPart_add_root_mul_oddPart s f)]
      exact sub_mem hf (Ideal.mul_mem_left _ _ ho)
    rw [← Ω.evenPart_add_root_mul_oddPart s f, add_smul, mul_smul,
      key _ hev (Ω.evenPart_invariant s f), key _ ho (Ω.oddPart_invariant s f), smul_zero,
      add_zero]
  intro i hi hinv
  obtain ⟨g, hg⟩ := X_dvd_sub_killVar (k := k) c i
  have hi0 : killVar k c i ∈ 𝒞.ideal w := hl.inv_mem _ (by
    rw [show killVar k c i = i - X c * g by rw [← hg, sub_sub_cancel]]
    exact sub_mem hi (Ideal.mul_mem_right _ _ hl.X_mem)) (Ω.refl_killVar c i)
  set p := Ω.evenPart s g
  set q := Ω.oddPart s g
  have hp := Ω.evenPart_invariant s g
  have hq := Ω.oddPart_invariant s g
  obtain ⟨h1, h2⟩ := (h.eqs (a := i - X c * p) (b := -(X c * q)) (r := killVar k c i)
    (by linear_combination -X c * Ω.evenPart_add_root_mul_oddPart s g + hg)
    (by rw [map_sub, map_mul, hinv, hc, hp]) (by rw [map_neg, map_mul, hc, hq])).1 (he _ hi0)
  have hE := ((h.eqs_invariant
    (r := X c * (Ω.root s * Ω.root s - (2 * X c - Ω.nbrSum s) * (2 * X c - Ω.nbrSum s)))
    (by simp only [map_mul, map_sub, hc, map_ofNat, Ω.refl_nbrSum, Ω.refl_root]; ring)).1
    (he _ (by
      have e : X c * (Ω.root s * Ω.root s -
          (2 * X c - Ω.nbrSum s) * (2 * X c - Ω.nbrSum s)) =
          (-4 * (X s + X c - Ω.nbrSum s)) * (X c * (X c - X s)) := by
        rw [Ω.root_eq]; ring
      rw [e]
      exact Ideal.mul_mem_left _ _ hl.rel_mem))).2
  have hx : (X c : MvPolynomial S k) • x = (X c * (2 * X c - Ω.nbrSum s)) • y := by
    rw [hz, smul_sub, sub_eq_zero, smul_smul] at hXz
    exact hXz.symm
  have hqx : (X c * q) • x = (X c * q * (2 * X c - Ω.nbrSum s)) • y := by
    rw [mul_comm (X c) q, mul_smul, hx, smul_smul, mul_assoc]
  have hy2 : (i - X c * p) • y = (X c * q * (2 * X c - Ω.nbrSum s)) • y := by
    rw [neg_smul, hqx, neg_add_eq_zero] at h2
    exact h2.symm
  have hax : (i - X c * p) • x = (Ω.root s * Ω.root s * (X c * q)) • y := by
    rw [mul_neg, neg_smul, add_neg_eq_zero] at h1
    exact h1
  have hiz : i • z = (i - X c * p) • z := by
    rw [sub_smul, mul_comm (X c) p, mul_smul, hXz, smul_zero, sub_zero]
  rw [hiz, hz, smul_sub, smul_comm (i - X c * p) (2 * X c - Ω.nbrSum s) y, hy2, hax, smul_smul,
    ← sub_smul]
  have e : (2 * X c - Ω.nbrSum s) * (X c * q * (2 * X c - Ω.nbrSum s)) -
      Ω.root s * Ω.root s * (X c * q) =
      (-q) * (X c * (Ω.root s * Ω.root s -
        (2 * X c - Ω.nbrSum s) * (2 * X c - Ω.nbrSum s))) := by ring
  rw [e, mul_smul, hE, smul_zero]

/-- The negligibility criterion one step back. -/
theorem IsLeafStep.negligible_iff (h : Ω.IsTwist (𝒞.π v) u)
    (he : 𝒞.IsSolution w (u x + Ω.root (𝒞.π v) • u y)) :
    𝒞.Negligible w (u x + Ω.root (𝒞.π v) • u y) ↔
      𝒞.Negligible v ((2 * X (𝒞.π w) - Ω.nbrSum (𝒞.π v)) • y - x) := by
  set c := 𝒞.π w with hc_def
  set s := 𝒞.π v with hs_def
  set z := (2 * X c - Ω.nbrSum s) • y - x with hz
  have hcs : c ≠ s := hl.ne
  have hc : Ω.refl s (X c) = X c := Ω.refl_X_of_ne hcs
  have hXz := hl.X_smul h he
  rw [← hc_def, ← hs_def, ← hz] at hXz
  have hinv : Ω.refl s (2 * X c - Ω.nbrSum s) = 2 * X c - Ω.nbrSum s := by
    simp only [map_sub, map_mul, map_ofNat, hc, Ω.refl_nbrSum]
  have hsplit : u x + Ω.root s • u y =
      (2 * X c - Ω.nbrSum s + Ω.root s) • u y - u z := by
    rw [hz, map_sub, h.invLinear _ hinv, add_smul]; abel
  have hzero : 𝒞.Negligible w ((2 * X c - Ω.nbrSum s + Ω.root s) • u y) := by
    refine negligible_smul ?_ ?_ _
    · rw [map_add, map_sub, constCoeff_mul, constCoeff_X, Ω.constCoeff_nbrSum, Ω.constCoeff_root]
      ring
    · rw [map_add, map_sub, linCoeff_mul, constCoeff_X, linCoeff_X, if_pos rfl,
        Ω.linCoeff_nbrSum, if_neg hcs, Ω.linCoeff_root, hl.entry_fwd,
        ← map_ofNat (C (σ := S) (R := k)) 2, constCoeff_C, linCoeff_C]
      ring
  rw [hsplit]
  have huz : 𝒞.Negligible w (u z) ↔
      ∀ g : M →+ 𝒞.CellRing w, Ω.IsInvLinear s g → 𝒞.cellLin w (g z) = 0 := by
    rw [show u z = u z + Ω.root s • u 0 by rw [map_zero, smul_zero, add_zero],
      negligible_twist_iff h]
    exact forall₂_congr fun g _ => by rw [map_zero g, smul_zero, add_zero]
  constructor
  · intro hn g
    have hu : 𝒞.Negligible w (u z) := by
      simpa using (hzero.sub hn)
    rw [huz] at hu
    let η : 𝒞.CellRing v →ₗ[MvPolynomial S k] 𝒞.CellRing w :=
      Submodule.mapQ _ _ (LinearMap.lsmul (MvPolynomial S k) _ (X c - X s)) fun f hf => by
        rw [Submodule.mem_comap, LinearMap.lsmul_apply, smul_eq_mul]
        obtain ⟨r, hr⟩ := X_dvd_sub_killVar (k := k) c f
        rw [eq_add_of_sub_eq hr, mul_add]
        refine add_mem ?_ (Ideal.mul_mem_left _ _ (hl.inv_mem _ ?_ (Ω.refl_killVar c f)))
        · rw [show (X c - X s : MvPolynomial S k) * (X c * r) = r * (X c * (X c - X s)) by ring]
          exact Ideal.mul_mem_left _ _ hl.rel_mem
        · rw [show killVar k c f = f - X c * r by rw [← hr, sub_sub_cancel]]
          exact sub_mem hf (Ideal.mul_mem_right _ _ hl.X_mem)
    have h1 := hu (η.toAddMonoidHom.comp ((𝒞.cellDemazure v).comp g.toAddMonoidHom))
      ((Ω.isInvLinear_linearMap _ η).comp
        ((isInvLinear_cellDemazure v).comp (Ω.isInvLinear_linearMap _ g)))
    obtain ⟨f, hf⟩ := 𝒞.cellMk_surjective v (𝒞.cellDemazure v (g z))
    have h2 : 𝒞.cellConst v (𝒞.cellDemazure v (g z)) = 0 := by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
        ← hf] at h1
      rw [show η (𝒞.cellMk v f) = 𝒞.cellMk w ((X c - X s) * f) from rfl, cellLin_mk,
        linCoeff_mul] at h1
      simp only [map_sub, constCoeff_X, sub_zero, zero_mul, zero_add, linCoeff_X, ← hc_def,
        if_true, if_neg hcs.symm, one_mul] at h1
      rw [← hf, cellConst_mk]
      exact h1
    rwa [cellConst_cellDemazure] at h2
  · intro hn
    refine hzero.sub (huz.2 fun g hg => ?_)
    have h1 : (X c : MvPolynomial S k) • g z = 0 := by rw [← hg _ hc, hXz, map_zero]
    obtain ⟨f, hf⟩ := 𝒞.cellMk_surjective w (g z)
    rw [← hf, smul_cellMk] at h1
    have h2 := 𝒞.linCoeff_ideal v _
      (hl.le (𝒞.demazure_mem w _ (Ideal.Quotient.eq_zero_iff_mem.1 h1)))
    rw [← hc_def, Ω.demazure_mul, Ω.demazure_X_self, Ω.refl_X_self, one_mul, map_add,
      linCoeff_mul, map_sub, map_sub, constCoeff_X, Ω.constCoeff_root, linCoeff_X,
      if_neg hcs, Ω.linCoeff_root, ← hs_def, hl.entry_back, Ω.constCoeff_demazure] at h2
    have h3 : 𝒞.cellLin v ((𝒞.cellProj w v hl.le) (g z)) = 0 :=
      cellLin_eq_zero_of_negligible hn ((𝒞.cellProj w v hl.le).toAddMonoidHom.comp g)
        ((Ω.isInvLinear_linearMap _ (𝒞.cellProj w v hl.le)).comp hg)
    rw [← hf, cellProj_mk, cellLin_mk, ← hs_def] at h3
    rw [← hf, cellLin_mk, ← hc_def]
    linear_combination h2 - h3

omit hl

/-! ### A letter of the support that is not adjacent -/

/-- A twist at a letter not adjacent to that of the vertex is negligible there, if some relation
fixed at the letter of the vertex forces constant terms to vanish at a vertex before. -/
theorem negligible_of_far (h : Ω.IsTwist t u) (hentry : Ω.entry (𝒞.π v) t = 0) {w : V}
    (hle : 𝒞.ideal v ≤ 𝒞.ideal w) {f : MvPolynomial S k} (hf : f ∈ 𝒞.ideal v)
    (he0 : Ω.refl (𝒞.π v) (Ω.evenPart t f) = Ω.evenPart t f)
    (ho0 : Ω.refl (𝒞.π v) (Ω.oddPart t f) = Ω.oddPart t f)
    (hkey : ∀ p q : MvPolynomial S k, Ω.oddPart t f * p + Ω.evenPart t f * q ∈ 𝒞.ideal w →
      constCoeff k p = 0)
    (he : 𝒞.IsSolution v (u x + Ω.root t • u y)) :
    𝒞.Negligible v (u x + Ω.root t • u y) := by
  rw [negligible_twist_iff h]
  intro g hg
  rw [map_add, cellLin_smul, Ω.constCoeff_root, Ω.linCoeff_root, hentry, zero_mul, zero_mul,
    add_zero, add_zero]
  have h1 := ((h.eqs (Ω.evenPart_add_root_mul_oddPart t f) (Ω.evenPart_invariant t f)
    (Ω.oddPart_invariant t f)).1 (he f hf)).2
  have h2 := congrArg (fun q => 𝒞.cellProj v w hle (𝒞.cellDemazure v (g q))) h1
  simp only [map_add, map_zero, hg _ (Ω.evenPart_invariant t f), hg _ (Ω.oddPart_invariant t f),
    isInvLinear_cellDemazure v _ he0, isInvLinear_cellDemazure v _ ho0, map_smul] at h2
  obtain ⟨p, hp⟩ := 𝒞.cellMk_surjective w (𝒞.cellProj v w hle (𝒞.cellDemazure v (g x)))
  obtain ⟨q, hq⟩ := 𝒞.cellMk_surjective w (𝒞.cellProj v w hle (𝒞.cellDemazure v (g y)))
  rw [← hp, ← hq, smul_cellMk, smul_cellMk, ← map_add] at h2
  have h3 := hkey p q (Ideal.Quotient.eq_zero_iff_mem.1 h2)
  rw [← cellConst_cellDemazure, ← cellConst_cellProj hle, ← hp, cellConst_mk, h3]

end Cells

end CellAction
