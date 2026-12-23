/-
Sequences of Möbius transformations that collapse the sphere to a point.
-/
import Canon.Lemmas.Kleinian.Uniformisation.LimitCurve.Mobius

/-!
# Collapsing Möbius transformations

In a Gromov limit the change of parameters between neighbouring components converges to a node,
uniformly on compact parts of the sphere less the opposite node.  The inverse changes then
collapse to the opposite node, and changes of the two parameters by convergent families move the
nodes only.  So it is enough to know the affine maps of small scale.

## Main definition

* `Symplectic.GromovCompactness.CollapsesTo g l b a`: the transformations `g i` tend to the
  constant `a` uniformly on compact parts of the sphere less `b`, as continuous convergence.

## Main results

* `CollapsesTo.inv`, `CollapsesTo.mul_mul`: inverses and changes of parameters.
* `collapsesTo_affine`: affine maps whose scales tend to zero.
-/

open Filter Topology Set OnePoint Matrix

noncomputable section

namespace Symplectic.GromovCompactness

/-- The transformations `g i` collapse the sphere less `b` to the point `a`. -/
def CollapsesTo {ι : Type*} (g : ι → GL (Fin 2) ℂ) (l : Filter ι) (b a : OnePoint ℂ) : Prop :=
  ∀ x, x ≠ b → Tendsto (fun q : ι × OnePoint ℂ => g q.1 • q.2) (l ×ˢ 𝓝 x) (𝓝 a)

variable {ι : Type*} {l : Filter ι} {g g' h k : ι → GL (Fin 2) ℂ} {H K : GL (Fin 2) ℂ}
  {a b : OnePoint ℂ}

/-- Collapse passes to a subfamily. -/
theorem CollapsesTo.comp {κ : Type*} {l' : Filter κ} (hg : CollapsesTo g l b a) {f : κ → ι}
    (hf : Tendsto f l' l) : CollapsesTo (fun i => g (f i)) l' b a := fun x hx => by
  have h := (hg x hx).comp (hf.prodMap (tendsto_id (x := 𝓝 x)))
  simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] using h

/-- Collapse depends only on the eventual family. -/
theorem CollapsesTo.congr (hg : CollapsesTo g l b a) (he : g =ᶠ[l] g') :
    CollapsesTo g' l b a := fun x hx => by
  refine (hg x hx).congr' ?_
  filter_upwards [(tendsto_fst (f := l) (g := 𝓝 x)).eventually he] with q hq
  exact congrArg (fun A : GL (Fin 2) ℂ => A • q.2) hq

/-- On a compact set without the exceptional point the collapse is uniform. -/
theorem CollapsesTo.eventually_forall (hg : CollapsesTo g l b a) {C : Set (OnePoint ℂ)}
    (hC : IsCompact C) (hb : b ∉ C) {U : Set (OnePoint ℂ)} (hU : U ∈ 𝓝 a) :
    ∀ᶠ i in l, ∀ x ∈ C, g i • x ∈ U := by
  have hmem : {q : ι × OnePoint ℂ | g q.1 • q.2 ∈ U} ∈ l ×ˢ 𝓝ˢ C :=
    hC.mem_prod_nhdsSet_of_forall fun x hx => (hg x fun he => hb (he ▸ hx)).eventually_mem hU
  exact (Eventually.curry (p := fun q => g q.1 • q.2 ∈ U) hmem).mono
    fun _ hi => hi.self_of_nhdsSet

/-- **The inverses collapse the other way.** -/
theorem CollapsesTo.inv (hg : CollapsesTo g l b a) : CollapsesTo (fun i => (g i)⁻¹) l a b := by
  intro y hy
  rw [tendsto_def]
  intro U hU
  obtain ⟨V, hVU, hVo, hbV⟩ := mem_nhds_iff.1 hU
  obtain ⟨N, hN, M, hM, hdisj⟩ :=
    Filter.disjoint_iff.1 (disjoint_nhds_nhds.2 hy)
  filter_upwards [(hg.eventually_forall hVo.isClosed_compl.isCompact
    (fun hb => hb hbV) hM).prod_mk hN] with q hq
  refine hVU (by_contra fun hcon => hdisj.notMem_of_mem_left hq.2 ?_)
  simpa using hq.1 ((g q.1)⁻¹ • q.2) hcon

/-- **Changes of parameters** by convergent families move the two points. -/
theorem CollapsesTo.mul_mul (hg : CollapsesTo g l b a) (hh : Tendsto h l (𝓝 H))
    (hk : Tendsto k l (𝓝 K)) :
    CollapsesTo (fun i => h i * g i * k i) l (K⁻¹ • b) (H • a) := by
  intro x hx
  have hx' : K • x ≠ b := fun he => hx (by rw [← he, inv_smul_smul])
  have hk' : Tendsto (fun q : ι × OnePoint ℂ => k q.1 • q.2) (l ×ˢ 𝓝 x) (𝓝 (K • x)) := by
    have h' := (continuous_gl_smul_prod.tendsto (K, x)).comp
      ((hk.comp (tendsto_fst (f := l) (g := 𝓝 x))).prodMk_nhds tendsto_snd)
    simpa only [Function.comp_def] using h' 
  have hg' := (hg _ hx').comp (tendsto_fst.prodMk hk')
  have h' := (continuous_gl_smul_prod.tendsto (H, a)).comp ((hh.comp tendsto_fst).prodMk_nhds hg')
  simpa only [Function.comp_def, mul_smul] using h' 

/-- A conjugate of a collapse. -/
theorem CollapsesTo.conj (hg : CollapsesTo g l b a) (A B : GL (Fin 2) ℂ) :
    CollapsesTo (fun i => A * g i * B) l (B⁻¹ • b) (A • a) :=
  hg.mul_mul tendsto_const_nhds tendsto_const_nhds

/-- The map `z ↦ c + r * z`, as a Möbius transformation, for `r ≠ 0`. -/
def affineGL (c r : ℂ) (hr : r ≠ 0) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![r, c; 0, 1] (by simp [det_fin_two, hr])

/-- The value at a point of the plane. -/
@[simp] theorem affineGL_smul_coe {c r : ℂ} (hr : r ≠ 0) (z : ℂ) :
    affineGL c r hr • (z : OnePoint ℂ) = ((c + r * z : ℂ) : OnePoint ℂ) := by
  simp [affineGL, smul_some_eq_ite, GeneralLinearGroup.mkOfDetNeZero, add_comm]

/-- The point at infinity is fixed. -/
@[simp] theorem affineGL_smul_infty {c r : ℂ} (hr : r ≠ 0) : affineGL c r hr • ∞ = (∞ : OnePoint ℂ) := by
  simp [affineGL, smul_infty_eq_ite, GeneralLinearGroup.mkOfDetNeZero]

/-- **Affine maps of small scale** collapse the plane to the limit of their centres. -/
theorem collapsesTo_affine {c r : ι → ℂ} (hr : ∀ i, r i ≠ 0) {c₀ : ℂ} (hc : Tendsto c l (𝓝 c₀))
    (hr0 : Tendsto r l (𝓝 0)) :
    CollapsesTo (fun i => affineGL (c i) (r i) (hr i)) l ∞ (c₀ : OnePoint ℂ) := by
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z =>
    rw [nhds_coe_eq, prod_map_right, tendsto_map'_iff]
    refine ((continuous_coe.tendsto c₀).comp ?_).congr fun q => (affineGL_smul_coe (hr q.1) q.2).symm
    simpa using (hc.comp tendsto_fst).add ((hr0.comp tendsto_fst).mul
      (tendsto_snd (f := l) (g := 𝓝 z)))

end Symplectic.GromovCompactness
