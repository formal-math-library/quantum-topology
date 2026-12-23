/-
Closed curves and the homotopy classes of their periods.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Convex.PathConnected

/-!
# The class of a period of a closed curve

For a curve `γ : ℝ → X` the piece between two times gives a class of paths, additive in the times.
Two closed curves whose periods have conjugate classes are freely homotopic as maps of
`AddCircle 1`.

## Main definitions

* `AddCircle.intervalClass γ hγ a b`: the class of the piece of `γ` from `a` to `b`.

## Main statements

* `AddCircle.homotopic_of_conj`: conjugate periods give freely homotopic closed curves.
-/

open Set unitInterval

noncomputable section

namespace AddCircle

variable {X : Type*} [TopologicalSpace X]

/-- Two paths of the line with the same ends are homotopic. -/
private theorem homotopic_real {a b : ℝ} (p q : Path a b) : p.Homotopic q :=
  ⟨⟨⟨⟨fun z => (1 - (z.1 : ℝ)) * p z.2 + (z.1 : ℝ) * q z.2, by fun_prop⟩,
    fun t => by simp, fun t => by simp⟩, fun s t ht => by
      rcases ht with rfl | rfl <;> simp <;> ring⟩⟩

/-- The class of the piece of the curve `γ` between the times `a` and `b`. -/
def intervalClass (γ : ℝ → X) (hγ : Continuous γ) (a b : ℝ) :
    Path.Homotopic.Quotient (γ a) (γ b) :=
  .mk ((Path.segment a b).map hγ)

/-- Pieces which follow each other make the piece between the outer times. -/
theorem intervalClass_trans (γ : ℝ → X) (hγ : Continuous γ) (a b c : ℝ) :
    (intervalClass γ hγ a b).trans (intervalClass γ hγ b c) = intervalClass γ hγ a c := by
  rw [intervalClass, intervalClass, ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
  exact Path.Homotopic.Quotient.eq.2 ((homotopic_real _ (Path.segment a c)).map ⟨γ, hγ⟩)

/-- The piece of length zero is constant. -/
theorem intervalClass_self (γ : ℝ → X) (hγ : Continuous γ) (a : ℝ) :
    intervalClass γ hγ a a = Path.Homotopic.Quotient.refl (γ a) := by
  rw [← Path.Homotopic.Quotient.mk_refl]
  exact Path.Homotopic.Quotient.eq.2 ((homotopic_real _ (Path.refl a)).map ⟨γ, hγ⟩)

/-- A homotopy of closed paths on the unit interval gives one of closed curves. -/
theorem homotopic_of_family {α β : C(AddCircle (1 : ℝ), X)} (K : C(I × I, X))
    (hK : ∀ u, K (u, 0) = K (u, 1)) (h0 : ∀ t : I, K (0, t) = α (t : ℝ))
    (h1 : ∀ t : I, K (1, t) = β (t : ℝ)) : α.Homotopic β := by
  let G : I × ℝ → X := fun z => K (z.1, ⟨Int.fract z.2, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have hG : Continuous G := by
    have hc : ContinuousOn (Function.uncurry fun (u : I) (s : ℝ) =>
        K (u, Set.projIcc 0 1 zero_le_one s)) (univ ×ˢ Icc (0 : ℝ) 1) :=
      (K.continuous.comp (continuous_fst.prodMk
        (continuous_projIcc.comp continuous_snd))).continuousOn
    have h := hc.comp_fract' fun u => by simpa using hK u
    refine h.congr fun z => ?_
    simp only [G]
    rw [Set.projIcc_of_mem _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩]
  have hq : IsOpenQuotientMap (Prod.map id (↑) : I × ℝ → I × AddCircle (1 : ℝ)) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  have hper : ∀ (u : I) (s s' : ℝ), (s : AddCircle (1 : ℝ)) = s' → G (u, s) = G (u, s') := by
    intro u s s' h
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_iff_sub_mem).1 h)
    rw [zsmul_eq_mul, mul_one] at hn
    simp only [G]
    congr 3
    rw [show s = s' + (n : ℝ) by linarith, Int.fract_add_intCast]
  let H : I × AddCircle (1 : ℝ) → X := fun z => G (z.1, Quotient.out z.2)
  have hcomp : H ∘ (Prod.map id (↑) : I × ℝ → I × AddCircle (1 : ℝ)) = G := funext fun z =>
    hper _ _ _ (Quotient.out_eq (z.2 : AddCircle (1 : ℝ)))
  have hH : Continuous H := hq.continuous_comp_iff.1 (hcomp ▸ hG)
  have hval : ∀ (γ : C(AddCircle (1 : ℝ), X)) (u : I), (∀ t : I, K (u, t) = γ (t : ℝ)) →
      ∀ z, H (u, z) = γ z := by
    intro γ u hu z
    show K (u, _) = γ z
    rw [hu]
    conv_rhs => rw [← Quotient.out_eq z]
    congr 1
    refine (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_zmultiples_iff.2
      ⟨-⌊Quotient.out z⌋, ?_⟩)
    rw [zsmul_eq_mul, mul_one, Int.cast_neg]
    show -(⌊_⌋ : ℝ) = Int.fract _ - _
    rw [Int.fract]
    ring
  exact ⟨⟨⟨H, hH⟩, hval α 0 h0, hval β 1 h1⟩⟩

/-- A closed curve is freely homotopic to the same curve read from another time. -/
theorem homotopic_rotate (α : C(AddCircle (1 : ℝ), X)) (a : ℝ) :
    α.Homotopic (α.comp ⟨fun z => z + (a : AddCircle (1 : ℝ)), by fun_prop⟩) :=
  ⟨⟨⟨fun z => α (z.2 + (((z.1 : ℝ) * a : ℝ) : AddCircle (1 : ℝ))), by fun_prop⟩,
    fun z => by simp, fun z => by simp⟩⟩

/-- The closed curves of two closed paths which are conjugate are homotopic through closed
paths. -/
theorem exists_family_of_conj {x y : X} (c : Path x y) (q : Path y y) :
    ∃ K : C(I × I, X), (∀ u, K (u, 0) = K (u, 1)) ∧
      (∀ t, K (0, t) = c.trans (q.trans c.symm) t) ∧
      ∀ t, K (1, t) = ((Path.refl y).trans (q.trans (Path.refl y))) t := by
  let C : ∀ u : I, Path (c u) y := fun u =>
    { toFun := fun t => c (max u t)
      continuous_toFun := c.continuous.comp (continuous_const.max continuous_id)
      source' := by simp
      target' := by simp [max_eq_right (unitInterval.le_one' (t := u))] }
  have hC : Continuous (fun z : I × I => C z.1 z.2) :=
    c.continuous.comp (continuous_fst.max continuous_snd)
  have h := Path.trans_continuous_family C hC (fun u => q.trans (C u).symm)
    (Path.trans_continuous_family (fun _ : I => q) (q.continuous.comp continuous_snd)
      (fun u => (C u).symm) (Path.symm_continuous_family C hC))
  refine ⟨⟨_, h⟩, fun u => ?_, fun t => ?_, fun t => ?_⟩
  · show (C u).trans (q.trans (C u).symm) 0 = (C u).trans (q.trans (C u).symm) 1
    simp
  · show (C 0).trans (q.trans (C 0).symm) t = _
    simp [Path.trans_apply, C]
  · show (C 1).trans (q.trans (C 1).symm) t = _
    have hmax : ∀ s : I, max (1 : I) s = 1 := fun s => max_eq_left unitInterval.le_one'
    simp [Path.trans_apply, C, hmax]

/-- **Closed curves with conjugate periods are freely homotopic.**  Let the closed curves `α` and
`β` be given by paths `p` and `q` on a period from the times `a` and `b`; if the class of `p` is
the conjugate of that of `q`, then `α` and `β` are freely homotopic. -/
theorem homotopic_of_conj {α β : C(AddCircle (1 : ℝ), X)} {x y : X} {a b : ℝ}
    {p : Path x x} {q : Path y y} (hp : ∀ t : I, p t = α ((a + t : ℝ) : AddCircle (1 : ℝ)))
    (hq : ∀ t : I, q t = β ((b + t : ℝ) : AddCircle (1 : ℝ))) (c : Path.Homotopic.Quotient x y)
    (h : Path.Homotopic.Quotient.mk p = c.trans ((Path.Homotopic.Quotient.mk q).trans c.symm)) :
    α.Homotopic β := by
  induction c using Path.Homotopic.Quotient.ind with | mk c => ?_
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq] at h
  have step : ∀ {z : X} {r r' : Path z z} (γ γ' : C(AddCircle (1 : ℝ), X)),
      r.Homotopic r' → (∀ t : I, r t = γ (t : ℝ)) → (∀ t : I, r' t = γ' (t : ℝ)) →
      γ.Homotopic γ' := by
    rintro z r r' γ γ' ⟨G⟩ h0 h1
    exact homotopic_of_family ⟨fun w => G w, G.continuous⟩
      (fun u => (G.source u).trans (G.target u).symm)
      (fun t => (G.apply_zero t).trans (h0 t)) (fun t => (G.apply_one t).trans (h1 t))
  have curve : ∀ {z : X} (r : Path z z), ∃ γ : C(AddCircle (1 : ℝ), X),
      ∀ t : I, r t = γ (t : ℝ) := by
    intro z r
    refine ⟨⟨AddCircle.liftIco 1 0 r.extend,
      AddCircle.liftIco_zero_continuous (by simp) r.continuous_extend.continuousOn⟩, fun t => ?_⟩
    rcases eq_or_ne t 1 with rfl | ht
    · have h1 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
        simp [AddCircle.coe_period]
      show r 1 = AddCircle.liftIco 1 0 r.extend ((1 : ℝ) : AddCircle (1 : ℝ))
      rw [h1, AddCircle.liftIco_zero_coe_apply (by simp)]
      simp
    · show r t = AddCircle.liftIco 1 0 r.extend _
      rw [AddCircle.liftIco_zero_coe_apply ⟨t.2.1, lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)⟩,
        Path.extend_extends']
  obtain ⟨K, hK, hK0, hK1⟩ := exists_family_of_conj c q
  obtain ⟨γ₁, hγ₁⟩ := curve (c.trans (q.trans c.symm))
  obtain ⟨γ₂, hγ₂⟩ := curve ((Path.refl y).trans (q.trans (Path.refl y)))
  have hα := (homotopic_rotate α a).trans (step _ γ₁ h
    (fun t => (hp t).trans (by simp [add_comm])) hγ₁)
  have hmid : γ₁.Homotopic γ₂ := homotopic_of_family K hK
    (fun t => (hK0 t).trans (hγ₁ t)) fun t => (hK1 t).trans (hγ₂ t)
  have hqq : ((Path.refl y).trans (q.trans (Path.refl y))).Homotopic q := by
    rw [← Path.Homotopic.Quotient.eq]
    simp
  exact (hα.trans hmid).trans ((step γ₂ _ hqq hγ₂
    (fun t => (hq t).trans (by simp [add_comm]))).trans (homotopic_rotate β b).symm)

end AddCircle
