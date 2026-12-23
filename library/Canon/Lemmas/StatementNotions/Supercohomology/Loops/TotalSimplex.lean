import Canon.Lemmas.StatementNotions.Supercohomology.GroupLaw

/-!
# Families of supercohomology cocycles

Stacks of supercohomology cocycles are associative up to coboundaries, and the cochains that they
bound satisfy the pentagon.  So the cocycles translate families of cocycles, one for each vertex of
a simplex, and two translations in a row are one translation.  The families up to translations are
the simplices of a space whose loops are supercohomology.

## Main definitions

* `StatementNotions.TotalSimplex ι`: the families of cocycles on the simplex with vertices `ι`.
* `StatementNotions.TotalSimplex.smul`: the translation of a family by a cocycle.

## Main results

* `StatementNotions.Supersimplex.associatorRoot_pentagon`: the pentagon.
* `StatementNotions.TotalSimplex.smul_smul`: two translations are one.
* `StatementNotions.TotalSimplex.eq_of_smul_eq`: a translation is determined by its effect.
-/

open HigherFusion

namespace StatementNotions

open Supercocycle Supersimplex

namespace Supersimplex

open BitExpr

variable {ι : Type} {n m l k : ι → ι → ι → ZMod 2} {β γ : ι → ι → ι → ι → ZMod 2}

set_option maxRecDepth 100000 in
/-- The pentagon for the associators of stacks. -/
theorem associatorRoot_pentagon
    (hn : ∀ a b c d, n b c d + n a c d + n a b d + n a b c = 0)
    (hm : ∀ a b c d, m b c d + m a c d + m a b d + m a b c = 0)
    (hl : ∀ a b c d, l b c d + l a c d + l a b d + l a b c = 0)
    (hk : ∀ a b c d, k b c d + k a c d + k a b d + k a b c = 0) (v : Fin 7 → ι) :
    associatorRoot (fun a b c => n a b c + m a b c) l k
        (fun a b c d => β a b c d + γ a b c d + cupOne m n a b c d) (v 0) (v 1) (v 2) (v 3) +
      associatorRoot n m (fun a b c => l a b c + k a b c) β (v 0) (v 1) (v 2) (v 3) =
    associatorRoot n m l β (v 0) (v 1) (v 2) (v 3) +
      associatorRoot n (fun a b c => m a b c + l a b c) k β (v 0) (v 1) (v 2) (v 3) +
      associatorRoot m l k γ (v 0) (v 1) (v 2) (v 3) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => n p q r
    | 1 => fun p q r _ => m p q r
    | 2 => fun p q r _ => l p q r
    | 3 => fun p q r _ => k p q r
    | 4 => β
    | _ => γ
  have h0 := lift_triangle x v 0 hn rfl
  have h1 := lift_triangle x v 1 hm rfl
  have h2 := lift_triangle x v 2 hl rfl
  have h3 := lift_triangle x v 3 hk rfl
  have h4 (i j k : Fin 7) : lift (β (v 0) (v i) (v j) (v k)) = eval (values x v) (tuple 4 i j k) :=
    lift_tuple x v 4 i j k
  have h5 (i j k : Fin 7) : lift (γ (v 0) (v i) (v j) (v k)) = eval (values x v) (tuple 5 i j k) :=
    lift_tuple x v 5 i j k
  simp only [cupOne, associatorRoot, lift_add, lift_mul, h0, h1, h2, h3, h4, h5, eval_add, eval_mul,
    eval_two, eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

/-- The coboundary of phases. -/
noncomputable def phaseBoundary (u : ι → ι → ι → ι → ι → ℂˣ) (a b c d e f : ι) : ℂˣ :=
  u b c d e f / u a c d e f * u a b d e f / u a b c e f * u a b c d f / u a b c d e

/-- A cocycle with its phases multiplied by a cocycle. -/
noncomputable def scale (x : Supersimplex ι) (u : ι → ι → ι → ι → ι → ℂˣ)
    (hu : ∀ a b c d e f, phaseBoundary u a b c d e f = 1) : Supersimplex ι :=
  { x with
    phase := fun a b c d e => x.phase a b c d e * u a b c d e
    phase_mem := fun _ _ _ _ _ => trivial
    phase_coboundary := fun a b c d e f => (coboundary_mul _ _ _ _ _ _ _ _).trans
      ((congrArg (_ * ·) (hu a b c d e f)).trans
        ((mul_one _).trans (x.phase_coboundary _ _ _ _ _ _))) }

/-- The coboundary of a cochain of degree three with values in the eighth roots of unity. -/
noncomputable def rootBoundary (F : ι → ι → ι → ι → ZMod 8) (a b c d e : ι) : ℂˣ :=
  root (F b c d e - F a c d e + F a b d e - F a b c e + F a b c d)

theorem phaseBoundary_rootBoundary (F : ι → ι → ι → ι → ZMod 8) (a b c d e f : ι) :
    phaseBoundary (rootBoundary F) a b c d e f = 1 := by
  simp only [phaseBoundary, rootBoundary, ← root_sub, ← root_add]
  rw [← root_zero]
  congr 1
  ring

end Supersimplex

/-- A simplex with vertices `ι` of the total space: a simplex of `Σ⁴SH` for each vertex, all with
the same trivialisation of the twist. -/
@[ext]
structure TotalSimplex (ι : Type) where
  /-- The trivialisation of the twist. -/
  parity : ι → ι → ZMod 2
  /-- The cocycle of a vertex. -/
  cocycle : ι → Supersimplex ι
  /-- All cocycles have this trivialisation. -/
  parity_cocycle (k : ι) : (cocycle k).parity = parity

namespace TotalSimplex

variable {ι κ : Type}

/-- The pullback of a simplex along a map of vertices. -/
def pullback (φ : κ → ι) (x : TotalSimplex ι) : TotalSimplex κ where
  parity a b := x.parity (φ a) (φ b)
  cocycle k := Supersimplex.pullback φ (x.cocycle (φ k))
  parity_cocycle k := congrArg (fun p a b => p (φ a) (φ b)) (x.parity_cocycle (φ k))

/-- Fermion parity translates the trivialisation of the twist. -/
def translate (p : ι → ZMod 2) (x : TotalSimplex ι) : TotalSimplex ι where
  parity a b := x.parity a b + (p a + p b)
  cocycle k := Supersimplex.translate p (x.cocycle k)
  parity_cocycle k := congrArg (fun q a b => q a b + (p a + p b)) (x.parity_cocycle k)

/-- The cochain by whose coboundary the cocycle of a vertex of a translate differs from a stack. -/
def translationRoot (y : Supersimplex ι) (x : TotalSimplex ι) (k a b c d : ι) : ZMod 8 :=
  associatorRoot y.majorana (x.cocycle a).majorana
    (fun p q r => (x.cocycle a).majorana p q r + (x.cocycle k).majorana p q r) y.fermion a b c d

/-- A cocycle translates the simplices with the same trivialisation of the twist. -/
noncomputable def smul (y : Supersimplex ι) (x : TotalSimplex ι) (h : x.parity = y.parity) :
    TotalSimplex ι where
  parity := y.parity
  cocycle k := (stack y (x.cocycle k) ((x.parity_cocycle k).trans h)).scale
    (rootBoundary (translationRoot y x k)) (phaseBoundary_rootBoundary _)
  parity_cocycle _ := rfl

theorem translationRoot_smul (z y : Supersimplex ι) (x : TotalSimplex ι) (h : y.parity = z.parity)
    (h' : x.parity = y.parity) (k a b c d : ι) :
    translationRoot z (smul y x h') k a b c d + translationRoot y x k a b c d =
      translationRoot (stack z y h) x k a b c d +
        associatorRoot z.majorana y.majorana (x.cocycle k).majorana z.fermion a b c d -
        associatorRoot z.majorana y.majorana (x.cocycle a).majorana z.fermion a b c d := by
  let l p q r := (x.cocycle a).majorana p q r + (x.cocycle k).majorana p q r
  have hl p q r s : l q r s + l p r s + l p q s + l p q r = 0 := by
    linear_combination (x.cocycle a).majorana_coboundary p q r s +
      (x.cocycle k).majorana_coboundary p q r s
  have h2 := associatorRoot_pentagon (β := z.fermion) (γ := y.fermion) z.majorana_coboundary
    y.majorana_coboundary (x.cocycle a).majorana_coboundary hl ![a, b, c, d, d, d, d]
  have h3 (u v : ZMod 2) : u + (u + v) = v := by
    revert u v
    decide
  have h4 (u v w : ZMod 2) : u + v + (u + w) = v + w := by
    revert u v w
    decide
  simp only [l, h3, Matrix.cons_val] at h2
  simp only [translationRoot, smul, scale, stack, h4]
  linear_combination -h2

/-- Two translations are one. -/
theorem smul_smul (z y : Supersimplex ι) (x : TotalSimplex ι) (h : y.parity = z.parity)
    (h' : x.parity = y.parity) :
    smul z (smul y x h') h = smul ((stack z y h).scale (rootBoundary fun a b c d =>
      -associatorRoot z.majorana y.majorana (x.cocycle a).majorana z.fermion a b c d)
        (phaseBoundary_rootBoundary _)) x (h'.trans h) := by
  refine TotalSimplex.ext rfl (funext fun k => Supersimplex.ext rfl ?_ ?_ ?_)
  · funext a b c
    exact (add_assoc _ _ _).symm
  · funext a b c d
    simp only [smul, stack, scale, cupOne]
    ring
  · funext a b c d e
    have hk := (x.parity_cocycle k).trans (h'.trans h)
    have h1 := stackRoot_assoc (twist_closed z.parity) z.majorana_coboundary y.majorana_coboundary
      (x.cocycle k).majorana_coboundary z.coboundary_fermion (h ▸ y.coboundary_fermion)
      (hk ▸ (x.cocycle k).coboundary_fermion) ![a, b, c, d, e, e, e]
    have h2 := translationRoot_smul z y x h h' k
    simp only [Matrix.cons_val] at h1
    have h3 {G : Type} [CommGroup G] (p q r s t u v s' t' u' v' : G)
        (h : t * u * (s * v) = s' * v' * (t' * u')) :
        p * (q * r * t * u) * s * v = p * q * s' * v' * r * t' * u' := by
      rw [show p * (q * r * t * u) * s * v = p * q * r * (t * u * (s * v)) by ac_rfl, h]
      ac_rfl
    refine h3 _ _ _ _ _ _ _ _ _ _ _ ?_
    simp only [rootBoundary, ← root_add]
    congr 1
    simp only [smul, stack, scale, translationRoot] at h2 ⊢
    rw [h]
    linear_combination -h1 + h2 b c d e - h2 a c d e + h2 a b d e - h2 a b c e + h2 a b c d

/-- A simplex with all phases multiplied by a cocycle. -/
noncomputable def scale (x : TotalSimplex ι) (u : ι → ι → ι → ι → ι → ℂˣ)
    (hu : ∀ a b c d e f, phaseBoundary u a b c d e f = 1) : TotalSimplex ι :=
  { x with
    cocycle := fun k => (x.cocycle k).scale u hu
    parity_cocycle := x.parity_cocycle }

theorem smul_scale (y : Supersimplex ι) (x : TotalSimplex ι) (h : x.parity = y.parity)
    (u : ι → ι → ι → ι → ι → ℂˣ) (hu : ∀ a b c d e f, phaseBoundary u a b c d e f = 1) :
    smul (y.scale u hu) x h = (smul y x h).scale u hu := by
  refine TotalSimplex.ext rfl (funext fun k => Supersimplex.ext rfl rfl rfl ?_)
  funext a b c d e
  have h2 {G : Type} [CommGroup G] (p q r s t : G) : p * t * q * r * s = p * q * r * s * t := by
    ac_rfl
  exact h2 _ _ _ _ _

/-- A cocycle whose lower layers vanish has closed phases. -/
theorem phaseBoundary_eq_one {y : Supersimplex ι} (hm : y.majorana = 0) (hf : y.fermion = 0)
    (a b c d e f : ι) : phaseBoundary y.phase a b c d e f = 1 :=
  (y.coboundary_phase a b c d e f).trans (by
    simp [hm, hf, phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary])

/-- Translation by a cocycle whose lower layers vanish. -/
theorem smul_eq_scale (y : Supersimplex ι) (x : TotalSimplex ι) (h : x.parity = y.parity)
    (hm : y.majorana = 0) (hf : y.fermion = 0) :
    smul y x h = x.scale y.phase (phaseBoundary_eq_one hm hf) := by
  refine TotalSimplex.ext h.symm (funext fun k => Supersimplex.ext
    ((x.parity_cocycle k).trans h).symm ?_ ?_ ?_)
  · funext a b c
    simp [smul, scale, Supersimplex.scale, stack, hm]
  · funext a b c d
    simp [smul, scale, Supersimplex.scale, stack, hm, hf, cupOne]
  · funext a b c d e
    have h0 : stackRoot (twist y.parity) y.majorana (x.cocycle k).majorana y.fermion
        (x.cocycle k).fermion a b c d e = 0 := by
      simp [hm, hf, stackRoot, stackExponent, stackSign, cross, cupOne, fermionCoboundary, lift]
    have h1 (a b c d) : translationRoot y x k a b c d = 0 := by
      simp [translationRoot, hm, hf, associatorRoot, lift]
    simp only [smul, scale, Supersimplex.scale, stack, h0, h1, rootBoundary, sub_self, add_zero,
      root_zero, mul_one]
    exact mul_comm _ _

/-- The inverse translation. -/
theorem exists_smul_smul (y : Supersimplex ι) (x : TotalSimplex ι) (h : x.parity = y.parity) :
    ∃ z h', smul z (smul y x h) h' = x := by
  let w := (stack (inverse y) y rfl).scale (rootBoundary fun a b c d =>
      -associatorRoot (inverse y).majorana y.majorana (x.cocycle a).majorana (inverse y).fermion
        a b c d) (phaseBoundary_rootBoundary _)
  have hm : w.majorana = 0 :=
    funext fun a => funext fun b => funext fun c => CharTwo.add_self_eq_zero _
  have hf : w.fermion = 0 := by
    have h1 (u v : ZMod 2) : u + v + u + v = 0 := by
      revert u v
      decide
    exact funext fun a => funext fun b => funext fun c => funext fun d => h1 _ _
  have hu (a b c d e f) : phaseBoundary w.phase⁻¹ a b c d e f = 1 := by
    rw [← inv_one, ← phaseBoundary_eq_one hm hf a b c d e f]
    simp only [phaseBoundary, Pi.inv_apply, div_eq_mul_inv, mul_inv, inv_inv]
  have h1 := (smul_scale (inverse y) (smul y x h) rfl _ hu).trans (congrArg (scale · w.phase⁻¹ hu)
    ((smul_smul (inverse y) y x rfl h).trans (smul_eq_scale w x h hm hf)))
  refine ⟨_, _, h1.trans (TotalSimplex.ext rfl (funext fun k => Supersimplex.ext rfl rfl rfl ?_))⟩
  funext a b c d e
  exact mul_inv_cancel_right _ _

/-- Two simplices are equivalent if they differ by a translation. -/
instance setoid (ι : Type) : Setoid (TotalSimplex ι) where
  r x x' := ∃ y h, smul y x h = x'
  iseqv :=
    { refl := fun x => ⟨zeroWith x.parity, rfl, (smul_eq_scale _ _ _ rfl rfl).trans
        (TotalSimplex.ext rfl (funext fun k => Supersimplex.ext rfl rfl rfl
          (funext fun a => funext fun b => funext fun c => funext fun d => funext fun e =>
            mul_one _)))⟩
      symm := fun {x x'} ⟨y, h, e⟩ => e ▸ exists_smul_smul y x h
      trans := fun {x x' x''} ⟨y, h, e⟩ ⟨z, h', e'⟩ => by
        subst e e'
        exact ⟨_, _, (smul_smul z y x h' h).symm⟩ }

/-- The translation that carries one simplex to another is unique. -/
theorem eq_of_smul_eq [Nonempty ι] {y y' : Supersimplex ι} {x : TotalSimplex ι}
    {h : x.parity = y.parity} {h' : x.parity = y'.parity} (e : smul y x h = smul y' x h') :
    y = y' := by
  obtain ⟨k⟩ := ‹Nonempty ι›
  have e1 := congrFun (congrArg cocycle e) k
  have hp : y.parity = y'.parity := h.symm.trans h'
  have hm : y.majorana = y'.majorana := funext fun a => funext fun b => funext fun c => by
    have e2 := congrArg (fun z : Supersimplex ι => z.majorana a b c) e1
    exact add_right_cancel (b := (x.cocycle k).majorana a b c) e2
  have hf : y.fermion = y'.fermion := funext fun a => funext fun b => funext fun c =>
    funext fun d => by
      have e2 := congrArg (fun z : Supersimplex ι => z.fermion a b c d) e1
      simp only [smul, Supersimplex.scale, stack, hm] at e2
      exact add_right_cancel (add_right_cancel e2)
  refine Supersimplex.ext hp hm hf ?_
  funext a b c d e
  have h3 {G : Type} [CommGroup G] {p p' q r r' s s' : G} (hr : r = r') (hs : s = s')
      (h : p * q * r * s = p' * q * r' * s') : p = p' := by
    subst hr hs
    exact mul_right_cancel (mul_right_cancel (mul_right_cancel h))
  refine h3 (q := (x.cocycle k).phase a b c d e)
    (r := root (stackRoot (twist y.parity) y.majorana (x.cocycle k).majorana y.fermion
      (x.cocycle k).fermion a b c d e)) ?_ ?_
    (congrArg (fun z : Supersimplex ι => z.phase a b c d e) e1)
  · rw [hp, hm, hf]
  · unfold translationRoot
    rw [hm, hf]

end TotalSimplex

end StatementNotions
