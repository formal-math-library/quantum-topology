/-
Framed tangles up to change of parametrisation, rescaling and isotopy: a constructor for framed
tangles out of component maps and framing fields that agree, on the parameter intervals, with a
reparametrisation of a given framed tangle; the rescaled framed tangle `FramedTangleB.rescale`;
constant, reparametrised, rescaled and concatenated smooth families; and the fact that
`FramedTangleB.IsReparam`, `FramedTangleB.IsRescaling`, `FramedTangleB.FixedEndIsotopic`,
`FramedTangleB.IsotopicB` and `FramedTangleB.FreeEndIsotopic` are equivalence relations, with the
implications between them; and the fixed-end isotopy given by an ambient isotopy of the box that
carries the framing along by its differential.
-/
import Canon.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.Family
import Canon.Lemmas.Tangle.FramedExamples
import Canon.Lemmas.Tangle.IsotopyExtension

open Set
open scoped ContDiff

namespace FramedTangleB

variable {a c : ℕ}

/-- `T.IsReparamOf w h arc' circle' arcFrame' circleFrame'` says that the component maps `arc'`,
`circle'` and the fields `arcFrame'`, `circleFrame'` along them are, on the parameter intervals,
those of the framed tangle `T` (in the box of width `w` and height `h`) after an
orientation-preserving change of parametrisation. This is `FramedTangleB.IsReparam` with the second
framed tangle replaced by bare maps. -/
def IsReparamOf (T : FramedTangleB a c) (w h : ℝ) (arc' : Fin a → ℝ → ℝ × ℝ × ℝ)
    (circle' : Fin c → ℝ → ℝ × ℝ × ℝ) (arcFrame' : Fin a → ℝ → ℝ × ℝ × ℝ)
    (circleFrame' : Fin c → ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)) (φ : Fin a → ℝ → ℝ) (ψ : Fin c → ℝ → ℝ),
    T.width = w ∧ T.height = h ∧
    (∀ i, TangleB.IsIncrDiffeo (φ i) ∧ φ i 0 = 0 ∧ φ i 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, arc' (σ i) t = T.arc i (φ i t) ∧
        arcFrame' (σ i) t = T.arcFrame i (φ i t)) ∧
    ∀ j, TangleB.IsIncrDiffeo (ψ j) ∧ (∀ t, ψ j (t + 1) = ψ j t + 1) ∧
      ∀ t, circle' (τ j) t = T.circle j (ψ j t) ∧ circleFrame' (τ j) t = T.circleFrame j (ψ j t)

/-- The underlying tangle of a framed tangle is reparametrised along with it. -/
theorem IsReparamOf.toTangleB {T : FramedTangleB a c} {w h : ℝ} {arc' : Fin a → ℝ → ℝ × ℝ × ℝ}
    {circle' : Fin c → ℝ → ℝ × ℝ × ℝ} {arcFrame' : Fin a → ℝ → ℝ × ℝ × ℝ}
    {circleFrame' : Fin c → ℝ → ℝ × ℝ × ℝ}
    (hT : T.IsReparamOf w h arc' circle' arcFrame' circleFrame') :
    T.toTangleB.IsReparamOf w h arc' circle' := by
  obtain ⟨σ, τ, φ, ψ, hw, hh, hφ, hψ⟩ := hT
  exact ⟨σ, τ, φ, ψ, hw, hh,
    fun i => ⟨(hφ i).1, (hφ i).2.1, (hφ i).2.2.1, fun t ht => ((hφ i).2.2.2 t ht).1⟩,
    fun j => ⟨(hψ j).1, (hψ j).2.1, fun t => ((hψ j).2.2 t).1⟩⟩

/-- `FramedTangleB.IsReparam` in terms of `FramedTangleB.IsReparamOf`. -/
theorem isReparam_iff_isReparamOf (T T' : FramedTangleB a c) :
    T.IsReparam T' ↔
      T.IsReparamOf T'.width T'.height T'.arc T'.circle T'.arcFrame T'.circleFrame := by
  constructor
  · rintro ⟨σ, τ, φ, ψ, h, hA, hC⟩
    exact ⟨σ, τ, φ, ψ, h.width_eq, h.height_eq,
      fun i => ⟨h.arc_diffeo i, h.arc_zero i, h.arc_one i, fun t ht => ⟨h.arc_eq i ht, hA i t ht⟩⟩,
      fun j => ⟨h.circle_diffeo j, h.circle_add_one j, fun t => ⟨h.circle_eq j t, hC j t⟩⟩⟩
  · rintro ⟨σ, τ, φ, ψ, hw, hh, hφ, hψ⟩
    exact ⟨σ, τ, φ, ψ, TangleB.IsReparamVia.of_forall hw hh
      (fun i => ⟨(hφ i).1, (hφ i).2.1, (hφ i).2.2.1, fun t ht => ((hφ i).2.2.2 t ht).1⟩)
      (fun j => ⟨(hψ j).1, (hψ j).2.1, fun t => ((hψ j).2.2 t).1⟩),
      fun i t ht => ((hφ i).2.2.2 t ht).2, fun j t => ((hψ j).2.2 t).2⟩

/-- The framed tangle with prescribed component maps and framing fields, given that these agree
on the parameter intervals with a reparametrisation of some framed tangle in the box of width `w`
and height `h`. -/
noncomputable def mkOfReparam (w h : ℝ) (arc' : Fin a → ℝ → ℝ × ℝ × ℝ)
    (circle' : Fin c → ℝ → ℝ × ℝ × ℝ) (arcFrame' : Fin a → ℝ → ℝ × ℝ × ℝ)
    (circleFrame' : Fin c → ℝ → ℝ × ℝ × ℝ) (harc : ∀ i, ContDiff ℝ ∞ (arc' i))
    (hframe : ∀ i, ContDiff ℝ ∞ (arcFrame' i))
    (H : ∃ T : FramedTangleB a c, T.IsReparamOf w h arc' circle' arcFrame' circleFrame') :
    FramedTangleB a c :=
  { TangleB.mkOfReparam w h arc' circle' harc
      (H.elim fun T hT => ⟨T.toTangleB, hT.toTangleB⟩) with
    arcFrame := arcFrame'
    circleFrame := circleFrame'
    arcFrame_not_tangent := by
      obtain ⟨T, σ, τ, φ, ψ, -, -, hφ, -⟩ := H
      intro i' t ht r he
      obtain ⟨i, rfl⟩ := σ.surjective i'
      obtain ⟨hd, h0, h1, heq⟩ := hφ i
      have hd2 : DifferentiableAt ℝ (T.arc i) (φ i t) :=
        ((T.arc_contDiff i).differentiable (by simp)) _
      have hcomp : HasDerivAt (fun t => T.arc i (φ i t))
          (deriv (φ i) t • deriv (T.arc i) (φ i t)) t :=
        hd2.hasDerivAt.scomp t (hd.hasDerivAt t)
      have hder : deriv (arc' (σ i)) t = deriv (φ i) t • deriv (T.arc i) (φ i t) := by
        rw [TangleB.deriv_eq_of_eqOn_Icc ht ((harc (σ i)).differentiable (by simp) t)
          hcomp.differentiableAt (fun u hu => (heq u hu).1), hcomp.deriv]
      have he' : arcFrame' (σ i) t = r • deriv (arc' (σ i)) t := he
      rw [(heq t ht).2, hder, smul_smul] at he'
      exact T.arcFrame_not_tangent i _ (hd.mem_Icc h0 h1 ht) _ he'
    arcFrame_zero := by
      obtain ⟨T, σ, τ, φ, ψ, -, -, hφ, -⟩ := H
      intro i'
      obtain ⟨i, rfl⟩ := σ.surjective i'
      obtain ⟨hd, h0, h1, heq⟩ := hφ i
      rw [(heq 0 (left_mem_Icc.2 zero_le_one)).2, h0]
      exact T.arcFrame_zero i
    arcFrame_one := by
      obtain ⟨T, σ, τ, φ, ψ, -, -, hφ, -⟩ := H
      intro i'
      obtain ⟨i, rfl⟩ := σ.surjective i'
      obtain ⟨hd, h0, h1, heq⟩ := hφ i
      rw [(heq 1 (right_mem_Icc.2 zero_le_one)).2, h1]
      exact T.arcFrame_one i
    arcFrame_contDiff := hframe
    circleFrame_not_tangent := by
      obtain ⟨T, σ, τ, φ, ψ, -, -, -, hψ⟩ := H
      intro j' t r he
      obtain ⟨j, rfl⟩ := τ.surjective j'
      obtain ⟨hd, h1, heq⟩ := hψ j
      have hd2 : DifferentiableAt ℝ (T.circle j) (ψ j t) :=
        ((T.circle_contDiff j).differentiable (by simp)) _
      have hcomp : HasDerivAt (fun t => T.circle j (ψ j t))
          (deriv (ψ j) t • deriv (T.circle j) (ψ j t)) t :=
        hd2.hasDerivAt.scomp t (hd.hasDerivAt t)
      have hfun : circle' (τ j) = fun t => T.circle j (ψ j t) := funext fun u => (heq u).1
      have he' : circleFrame' (τ j) t = r • deriv (circle' (τ j)) t := he
      rw [(heq t).2, hfun, hcomp.deriv, smul_smul] at he'
      exact T.circleFrame_not_tangent j _ _ he'
    circleFrame_periodic := by
      obtain ⟨T, σ, τ, φ, ψ, -, -, -, hψ⟩ := H
      intro j' t
      obtain ⟨j, rfl⟩ := τ.surjective j'
      rw [((hψ j).2.2 _).2, ((hψ j).2.2 _).2, (hψ j).2.1]
      exact T.circleFrame_periodic j _
    circleFrame_contDiff := by
      obtain ⟨T, σ, τ, φ, ψ, -, -, -, hψ⟩ := H
      intro j'
      obtain ⟨j, rfl⟩ := τ.surjective j'
      have : circleFrame' (τ j) = fun t => T.circleFrame j (ψ j t) :=
        funext fun u => ((hψ j).2.2 u).2
      rw [this]
      exact (T.circleFrame_contDiff j).comp (hψ j).1.contDiff }

/-- The framed tangle `mkOfReparam …` is a reparametrisation of any framed tangle from which its
data were obtained. -/
theorem isReparam_mkOfReparam {w h : ℝ} {arc' : Fin a → ℝ → ℝ × ℝ × ℝ}
    {circle' : Fin c → ℝ → ℝ × ℝ × ℝ} {arcFrame' : Fin a → ℝ → ℝ × ℝ × ℝ}
    {circleFrame' : Fin c → ℝ → ℝ × ℝ × ℝ} (harc : ∀ i, ContDiff ℝ ∞ (arc' i))
    (hframe : ∀ i, ContDiff ℝ ∞ (arcFrame' i))
    (H : ∃ T : FramedTangleB a c, T.IsReparamOf w h arc' circle' arcFrame' circleFrame')
    {T : FramedTangleB a c} (hT : T.IsReparamOf w h arc' circle' arcFrame' circleFrame') :
    T.IsReparam (mkOfReparam w h arc' circle' arcFrame' circleFrame' harc hframe H) :=
  (isReparam_iff_isReparamOf _ _).2 hT

/-! ### Change of parametrisation is an equivalence relation -/

/-- Two framed tangles with the same box whose component maps and framing fields agree on the
parameter intervals are reparametrisations of each other. -/
theorem isReparam_of_eqOn {T T' : FramedTangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arc i t = T.arc i t)
    (hcirc : ∀ j t, T'.circle j t = T.circle j t)
    (hA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arcFrame i t = T.arcFrame i t)
    (hC : ∀ j t, T'.circleFrame j t = T.circleFrame j t) : T.IsReparam T' :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ t => t, fun _ t => t, TangleB.IsReparamVia.of_forall hw hh
    (fun i => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun t ht => harc i t ht⟩)
    (fun j => ⟨TangleB.isIncrDiffeo_id, fun _ => rfl, fun t => hcirc j t⟩), hA, hC⟩

/-- Every framed tangle is a reparametrisation of itself. -/
theorem IsReparam.refl (T : FramedTangleB a c) : T.IsReparam T :=
  isReparam_of_eqOn rfl rfl (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)

/-- Change of parametrisation of framed tangles is symmetric. -/
theorem IsReparam.symm {T T' : FramedTangleB a c} (h : T.IsReparam T') : T'.IsReparam T := by
  obtain ⟨σ, τ, φ, ψ, h, hA, hC⟩ := h
  have e0 : ∀ k, Function.invFun (φ (σ.symm k)) 0 = 0 := fun k => by
    conv_lhs => rw [← h.arc_zero (σ.symm k)]
    exact (h.arc_diffeo (σ.symm k)).invFun_apply 0
  have e1 : ∀ k, Function.invFun (φ (σ.symm k)) 1 = 1 := fun k => by
    conv_lhs => rw [← h.arc_one (σ.symm k)]
    exact (h.arc_diffeo (σ.symm k)).invFun_apply 1
  refine ⟨σ.symm, τ.symm, fun k => Function.invFun (φ (σ.symm k)),
    fun l => Function.invFun (ψ (τ.symm l)), TangleB.IsReparamVia.of_forall h.width_eq.symm
      h.height_eq.symm (fun k => ?_) (fun l => ?_), fun k t ht => ?_, fun l t => ?_⟩
  · have hd := h.arc_diffeo (σ.symm k)
    refine ⟨hd.invFun, e0 k, e1 k, fun t ht => ?_⟩
    have hu := hd.invFun.mem_Icc (e0 k) (e1 k) ht
    have h2 := h.arc_eq (σ.symm k) hu
    rw [Equiv.apply_symm_apply, hd.apply_invFun] at h2
    exact h2.symm
  · have hd := h.circle_diffeo (τ.symm l)
    refine ⟨hd.invFun, hd.invFun_add_one (h.circle_add_one _), fun t => ?_⟩
    have h2 := h.circle_eq (τ.symm l) (Function.invFun (ψ (τ.symm l)) t)
    rw [Equiv.apply_symm_apply, hd.apply_invFun] at h2
    exact h2.symm
  · have hd := h.arc_diffeo (σ.symm k)
    have hu := hd.invFun.mem_Icc (e0 k) (e1 k) ht
    have h2 := hA (σ.symm k) _ hu
    rw [Equiv.apply_symm_apply, hd.apply_invFun] at h2
    exact h2.symm
  · have hd := h.circle_diffeo (τ.symm l)
    have h2 := hC (τ.symm l) (Function.invFun (ψ (τ.symm l)) t)
    rw [Equiv.apply_symm_apply, hd.apply_invFun] at h2
    exact h2.symm

/-- A reparametrisation of a reparametrisation is a reparametrisation, for bare maps in the last
place. -/
theorem IsReparam.trans_isReparamOf {T T' : FramedTangleB a c} {w h : ℝ}
    {arc'' : Fin a → ℝ → ℝ × ℝ × ℝ} {circle'' : Fin c → ℝ → ℝ × ℝ × ℝ}
    {arcFrame'' : Fin a → ℝ → ℝ × ℝ × ℝ} {circleFrame'' : Fin c → ℝ → ℝ × ℝ × ℝ}
    (h₁ : T.IsReparam T') (h₂ : T'.IsReparamOf w h arc'' circle'' arcFrame'' circleFrame'') :
    T.IsReparamOf w h arc'' circle'' arcFrame'' circleFrame'' := by
  obtain ⟨σ₁, τ₁, φ₁, ψ₁, h₁, hA₁, hC₁⟩ := h₁
  obtain ⟨σ₂, τ₂, φ₂, ψ₂, hw₂, hh₂, hφ₂, hψ₂⟩ := h₂
  refine ⟨σ₁.trans σ₂, τ₁.trans τ₂, fun i t => φ₁ i (φ₂ (σ₁ i) t),
    fun j t => ψ₁ j (ψ₂ (τ₁ j) t), h₁.width_eq.trans hw₂, h₁.height_eq.trans hh₂,
    fun i => ?_, fun j => ?_⟩
  · obtain ⟨hd₂, h0₂, h1₂, heq₂⟩ := hφ₂ (σ₁ i)
    refine ⟨(h₁.arc_diffeo i).comp hd₂, ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
    · show φ₁ i (φ₂ (σ₁ i) 0) = 0
      rw [h0₂, h₁.arc_zero]
    · show φ₁ i (φ₂ (σ₁ i) 1) = 1
      rw [h1₂, h₁.arc_one]
    · rw [Equiv.trans_apply, (heq₂ t ht).1]
      exact h₁.arc_eq i (hd₂.mem_Icc h0₂ h1₂ ht)
    · rw [Equiv.trans_apply, (heq₂ t ht).2]
      exact hA₁ i _ (hd₂.mem_Icc h0₂ h1₂ ht)
  · obtain ⟨hd₂, h1₂, heq₂⟩ := hψ₂ (τ₁ j)
    refine ⟨(h₁.circle_diffeo j).comp hd₂, fun t => ?_, fun t => ⟨?_, ?_⟩⟩
    · show ψ₁ j (ψ₂ (τ₁ j) (t + 1)) = ψ₁ j (ψ₂ (τ₁ j) t) + 1
      rw [h1₂, h₁.circle_add_one]
    · rw [Equiv.trans_apply, (heq₂ t).1]
      exact h₁.circle_eq j _
    · rw [Equiv.trans_apply, (heq₂ t).2]
      exact hC₁ j _

/-- A reparametrisation of a reparametrisation is a reparametrisation. -/
theorem IsReparam.trans {T T' T'' : FramedTangleB a c} (h₁ : T.IsReparam T')
    (h₂ : T'.IsReparam T'') : T.IsReparam T'' :=
  (isReparam_iff_isReparamOf _ _).2 (h₁.trans_isReparamOf ((isReparam_iff_isReparamOf _ _).1 h₂))

/-- Change of parametrisation is an equivalence relation on the framed tangles with given
numbers of components. -/
theorem isReparam_equivalence : Equivalence (IsReparam (a := a) (c := c)) :=
  ⟨IsReparam.refl, IsReparam.symm, IsReparam.trans⟩

/-! ### The differential of `(x, y, z) ↦ (f x, y, g z)` -/

/-- The derivative of an increasing diffeomorphism of the line is smooth. -/
theorem contDiff_deriv_of_isIncrDiffeo {f : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f) :
    ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.1 hf.contDiff).2

/-- A smooth field of vectors along a smooth map stays smooth when pushed forward by the
differential of `(x, y, z) ↦ (f x, y, g z)`. -/
theorem contDiff_scaleFrame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → ℝ}
    (hf : TangleB.IsIncrDiffeo f) (hg : TangleB.IsIncrDiffeo g) {γ ν : E → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ fun t =>
      (deriv f (γ t).1 * (ν t).1, (ν t).2.1, deriv g (γ t).2.2 * (ν t).2.2) :=
  (((contDiff_deriv_of_isIncrDiffeo hf).comp hγ.fst).mul hν.fst).prodMk
    (hν.snd.fst.prodMk (((contDiff_deriv_of_isIncrDiffeo hg).comp hγ.snd.snd).mul hν.snd.snd))

/-- If the image of a vector under the differential of `(x, y, z) ↦ (f x, y, g z)` is a multiple
of the velocity of the image of a curve, the vector is the same multiple of the velocity of the
curve. -/
theorem eq_smul_deriv_of_scaleFrame {f g : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f)
    (hg : TangleB.IsIncrDiffeo g) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {ν : ℝ × ℝ × ℝ}
    {t r : ℝ}
    (h : (deriv f (γ t).1 * ν.1, ν.2.1, deriv g (γ t).2.2 * ν.2.2) =
      r • deriv (fun t => (f (γ t).1, (γ t).2.1, g (γ t).2.2)) t) :
    ν = r • deriv γ t := by
  have hd : HasDerivAt γ (deriv γ t) t := ((hγ.differentiable (by simp)) t).hasDerivAt
  rw [(TangleB.hasDerivAt_scale (hf.hasDerivAt _) (hg.hasDerivAt _) hd).deriv] at h
  have e1 := congrArg Prod.fst h
  have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2 e3
  refine Prod.ext ?_ (Prod.ext e2 ?_)
  · have : deriv f (γ t).1 * ν.1 = deriv f (γ t).1 * (r * (deriv γ t).1) := by
      rw [e1]
      ring
    exact mul_left_cancel₀ (hf.deriv_pos _).ne' this
  · have : deriv g (γ t).2.2 * ν.2.2 = deriv g (γ t).2.2 * (r * (deriv γ t).2.2) := by
      rw [e3]
      ring
    exact mul_left_cancel₀ (hg.deriv_pos _).ne' this

/-- The derivative of the inverse of an increasing diffeomorphism at `f x` undoes the
multiplication by the derivative of `f` at `x`. -/
theorem deriv_invFun_mul {f : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f) (x u : ℝ) :
    deriv (Function.invFun f) (f x) * (deriv f x * u) = u := by
  rw [(MonotoneInterpolation.hasDerivAt_invFun hf.contDiff hf.deriv_pos x).deriv]
  exact inv_mul_cancel_left₀ (hf.deriv_pos x).ne' u

/-! ### The rescaled framed tangle -/

/-- The image of a framed tangle under the rescaling `(x, y, z) ↦ (f x, y, g z)` of its box,
where `f` and `g` are increasing diffeomorphisms of the line fixing `0`: the underlying tangle is
rescaled and the framing vectors are carried along by the differential of the rescaling. -/
noncomputable def rescale (T : FramedTangleB a c) (f g : ℝ → ℝ) (hf : TangleB.IsIncrDiffeo f)
    (hg : TangleB.IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) : FramedTangleB a c where
  toTangleB := T.toTangleB.rescale f g hf hg hf0 hg0
  arcFrame i t := (deriv f (T.arc i t).1 * (T.arcFrame i t).1, (T.arcFrame i t).2.1,
    deriv g (T.arc i t).2.2 * (T.arcFrame i t).2.2)
  circleFrame j t := (deriv f (T.circle j t).1 * (T.circleFrame j t).1, (T.circleFrame j t).2.1,
    deriv g (T.circle j t).2.2 * (T.circleFrame j t).2.2)
  arcFrame_not_tangent i t ht r he :=
    T.arcFrame_not_tangent i t ht r (eq_smul_deriv_of_scaleFrame hf hg (T.arc_contDiff i) he)
  arcFrame_zero i := by
    rw [T.arcFrame_zero i]
    simp
  arcFrame_one i := by
    rw [T.arcFrame_one i]
    simp
  arcFrame_contDiff i := contDiff_scaleFrame hf hg (T.arc_contDiff i) (T.arcFrame_contDiff i)
  circleFrame_not_tangent j t r he :=
    T.circleFrame_not_tangent j t r (eq_smul_deriv_of_scaleFrame hf hg (T.circle_contDiff j) he)
  circleFrame_periodic j t := by
    show (deriv f (T.circle j (t + 1)).1 * (T.circleFrame j (t + 1)).1,
      (T.circleFrame j (t + 1)).2.1,
      deriv g (T.circle j (t + 1)).2.2 * (T.circleFrame j (t + 1)).2.2) = _
    rw [T.circle_periodic j t, T.circleFrame_periodic j t]
  circleFrame_contDiff j :=
    contDiff_scaleFrame hf hg (T.circle_contDiff j) (T.circleFrame_contDiff j)

/-- The rescaled framed tangle is a rescaling of the framed tangle. -/
theorem isRescaling_rescale (T : FramedTangleB a c) {f g : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f)
    (hg : TangleB.IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    T.IsRescaling (T.rescale f g hf hg hf0 hg0) :=
  ⟨f, g, TangleB.isRescalingVia_rescale T.toTangleB hf hg hf0 hg0, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A rescaling of a framed tangle is a rescaled framed tangle. -/
theorem IsRescaling.exists_eq_rescale {T T' : FramedTangleB a c} (h : T.IsRescaling T') :
    ∃ (f g : ℝ → ℝ) (hf : TangleB.IsIncrDiffeo f) (hg : TangleB.IsIncrDiffeo g) (hf0 : f 0 = 0)
      (hg0 : g 0 = 0), T' = T.rescale f g hf hg hf0 hg0 := by
  obtain ⟨f, g, h, hA, hC⟩ := h
  exact ⟨f, g, h.diffeo_fst, h.diffeo_snd, h.fst_zero, h.snd_zero,
    ext_of h.eq_rescale hA hC⟩

/-- Rescaling a framed tangle by `f`, `g` and then by the inverse maps gives the framed tangle
back. -/
theorem rescale_rescale_invFun (T : FramedTangleB a c) {f g : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f)
    (hg : TangleB.IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf0' : Function.invFun f 0 = 0) (hg0' : Function.invFun g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).rescale (Function.invFun f) (Function.invFun g) hf.invFun
      hg.invFun hf0' hg0' = T :=
  ext_of (TangleB.rescale_rescale_invFun T.toTangleB hf hg hf0 hg0 hf0' hg0')
    (fun _ _ => Prod.ext (deriv_invFun_mul hf _ _) (Prod.ext rfl (deriv_invFun_mul hg _ _)))
    (fun _ _ => Prod.ext (deriv_invFun_mul hf _ _) (Prod.ext rfl (deriv_invFun_mul hg _ _)))

/-- Rescaling by the identity maps does nothing. -/
theorem rescale_id (T : FramedTangleB a c) :
    T.rescale (fun t => t) (fun t => t) TangleB.isIncrDiffeo_id TangleB.isIncrDiffeo_id rfl rfl
      = T :=
  ext_of (TangleB.ext_of rfl rfl (fun _ _ => rfl) (fun _ _ => rfl))
    (fun i t => by
      show ((deriv (fun t : ℝ => t) (T.arc i t).1) * (T.arcFrame i t).1, (T.arcFrame i t).2.1,
        (deriv (fun t : ℝ => t) (T.arc i t).2.2) * (T.arcFrame i t).2.2) = T.arcFrame i t
      simp)
    (fun j t => by
      show ((deriv (fun t : ℝ => t) (T.circle j t).1) * (T.circleFrame j t).1,
        (T.circleFrame j t).2.1,
        (deriv (fun t : ℝ => t) (T.circle j t).2.2) * (T.circleFrame j t).2.2)
          = T.circleFrame j t
      simp)

/-- Rescaling twice is rescaling by the composed maps. -/
theorem rescale_rescale (T : FramedTangleB a c) {f₁ g₁ f₂ g₂ : ℝ → ℝ}
    (hf₁ : TangleB.IsIncrDiffeo f₁) (hg₁ : TangleB.IsIncrDiffeo g₁) (hf₁0 : f₁ 0 = 0)
    (hg₁0 : g₁ 0 = 0) (hf₂ : TangleB.IsIncrDiffeo f₂) (hg₂ : TangleB.IsIncrDiffeo g₂)
    (hf₂0 : f₂ 0 = 0) (hg₂0 : g₂ 0 = 0) (hf0 : f₂ (f₁ 0) = 0) (hg0 : g₂ (g₁ 0) = 0) :
    (T.rescale f₁ g₁ hf₁ hg₁ hf₁0 hg₁0).rescale f₂ g₂ hf₂ hg₂ hf₂0 hg₂0 =
      T.rescale (fun t => f₂ (f₁ t)) (fun t => g₂ (g₁ t)) (hf₂.comp hf₁) (hg₂.comp hg₁) hf0
        hg0 := by
  have hd : ∀ {φ₁ φ₂ : ℝ → ℝ}, TangleB.IsIncrDiffeo φ₁ → TangleB.IsIncrDiffeo φ₂ → ∀ x u : ℝ,
      deriv φ₂ (φ₁ x) * (deriv φ₁ x * u) = deriv (fun t => φ₂ (φ₁ t)) x * u := by
    intro φ₁ φ₂ h₁ h₂ x u
    have hc : HasDerivAt (fun t => φ₂ (φ₁ t)) (deriv φ₂ (φ₁ x) * deriv φ₁ x) x :=
      (h₂.hasDerivAt (φ₁ x)).comp x (h₁.hasDerivAt x)
    rw [hc.deriv, mul_assoc]
  exact ext_of (TangleB.ext_of rfl rfl (fun _ _ => rfl) (fun _ _ => rfl))
    (fun _ _ => Prod.ext (hd hf₁ hf₂ _ _) (Prod.ext rfl (hd hg₁ hg₂ _ _)))
    (fun _ _ => Prod.ext (hd hf₁ hf₂ _ _) (Prod.ext rfl (hd hg₁ hg₂ _ _)))

/-! ### Rescaling is an equivalence relation -/

/-- Every framed tangle is a rescaling of itself. -/
theorem IsRescaling.refl (T : FramedTangleB a c) : T.IsRescaling T := by
  have h := isRescaling_rescale T TangleB.isIncrDiffeo_id TangleB.isIncrDiffeo_id rfl rfl
  rwa [rescale_id] at h

/-- Rescaling of framed tangles is symmetric. -/
theorem IsRescaling.symm {T T' : FramedTangleB a c} (h : T.IsRescaling T') :
    T'.IsRescaling T := by
  obtain ⟨f, g, hf, hg, hf0, hg0, rfl⟩ := h.exists_eq_rescale
  have h2 := isRescaling_rescale (T.rescale f g hf hg hf0 hg0) hf.invFun hg.invFun
    (hf.invFun_zero hf0) (hg.invFun_zero hg0)
  rwa [rescale_rescale_invFun] at h2

/-- A rescaling of a rescaling of a framed tangle is a rescaling. -/
theorem IsRescaling.trans {T T' T'' : FramedTangleB a c} (h₁ : T.IsRescaling T')
    (h₂ : T'.IsRescaling T'') : T.IsRescaling T'' := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hf₁0, hg₁0, rfl⟩ := h₁.exists_eq_rescale
  obtain ⟨f₂, g₂, hf₂, hg₂, hf₂0, hg₂0, rfl⟩ := h₂.exists_eq_rescale
  rw [rescale_rescale T hf₁ hg₁ hf₁0 hg₁0 hf₂ hg₂ hf₂0 hg₂0 (by rw [hf₁0, hf₂0])
    (by rw [hg₁0, hg₂0])]
  exact isRescaling_rescale T _ _ _ _

/-- Rescaling is an equivalence relation on the framed tangles with given numbers of
components. -/
theorem isRescaling_equivalence : Equivalence (IsRescaling (a := a) (c := c)) :=
  ⟨IsRescaling.refl, IsRescaling.symm, IsRescaling.trans⟩

/-- Rescaled reparametrisations are reparametrisations of the rescaled framed tangle. -/
theorem IsReparam.rescale {T T' : FramedTangleB a c} (h : T.IsReparam T') {f g : ℝ → ℝ}
    (hf : TangleB.IsIncrDiffeo f) (hg : TangleB.IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).IsReparam (T'.rescale f g hf hg hf0 hg0) := by
  obtain ⟨σ, τ, φ, ψ, h, hA, hC⟩ := h
  refine ⟨σ, τ, φ, ψ, TangleB.IsReparamVia.of_forall (congrArg f h.width_eq)
    (congrArg g h.height_eq)
    (fun i => ⟨h.arc_diffeo i, h.arc_zero i, h.arc_one i, fun t ht => ?_⟩)
    (fun j => ⟨h.circle_diffeo j, h.circle_add_one j, fun t => ?_⟩), fun i t ht => ?_,
    fun j t => ?_⟩
  · show (f (T'.arc (σ i) t).1, (T'.arc (σ i) t).2.1, g (T'.arc (σ i) t).2.2) = _
    rw [h.arc_eq i ht]
    rfl
  · show (f (T'.circle (τ j) t).1, (T'.circle (τ j) t).2.1, g (T'.circle (τ j) t).2.2) = _
    rw [h.circle_eq j t]
    rfl
  · show (deriv f (T'.arc (σ i) t).1 * (T'.arcFrame (σ i) t).1, (T'.arcFrame (σ i) t).2.1,
      deriv g (T'.arc (σ i) t).2.2 * (T'.arcFrame (σ i) t).2.2) = _
    rw [h.arc_eq i ht, hA i t ht]
    rfl
  · show (deriv f (T'.circle (τ j) t).1 * (T'.circleFrame (τ j) t).1,
      (T'.circleFrame (τ j) t).2.1,
      deriv g (T'.circle (τ j) t).2.2 * (T'.circleFrame (τ j) t).2.2) = _
    rw [h.circle_eq j t, hC j t]
    rfl

/-! ### Smooth families of framed tangles -/

/-- The framing vectors along the arcs of a smooth family are jointly smooth. -/
theorem IsSmoothFamily.contDiff_arcFrame {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F)
    (i : Fin a) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arcFrame i p.2 :=
  hF.2.1 i

/-- The framing vectors along the closed components of a smooth family are jointly smooth. -/
theorem IsSmoothFamily.contDiff_circleFrame {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F)
    (j : Fin c) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circleFrame j p.2 :=
  hF.2.2 j

/-- The constant family at a framed tangle is a smooth family. -/
theorem isSmoothFamily_const (T : FramedTangleB a c) : IsSmoothFamily fun _ => T :=
  ⟨TangleB.isSmoothFamily_const T.toTangleB, fun i => (T.arcFrame_contDiff i).comp contDiff_snd,
    fun j => (T.circleFrame_contDiff j).comp contDiff_snd⟩

/-- A smooth family of framed tangles composed with a smooth change of its parameter is a smooth
family. -/
theorem IsSmoothFamily.comp {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) : IsSmoothFamily fun s => F (ρ s) :=
  ⟨hF.1.comp hρ,
    fun i => (hF.contDiff_arcFrame i).comp ((hρ.comp contDiff_fst).prodMk contDiff_snd),
    fun j => (hF.contDiff_circleFrame j).comp ((hρ.comp contDiff_fst).prodMk contDiff_snd)⟩

/-- Rescaling every member of a smooth family of framed tangles gives a smooth family. -/
theorem IsSmoothFamily.rescale {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F) {f g : ℝ → ℝ}
    (hf : TangleB.IsIncrDiffeo f) (hg : TangleB.IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    IsSmoothFamily fun s => (F s).rescale f g hf hg hf0 hg0 :=
  ⟨hF.1.rescale hf hg hf0 hg0,
    fun i => contDiff_scaleFrame hf hg (hF.1.contDiff_arc i) (hF.contDiff_arcFrame i),
    fun j => contDiff_scaleFrame hf hg (hF.1.contDiff_circle j) (hF.contDiff_circleFrame j)⟩

/-- A family of framed tangles all built by `FramedTangleB.mkOfReparam` from jointly smooth
component maps and framing fields is a smooth family. -/
theorem isSmoothFamily_mkOfReparam {w h : ℝ} (A : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ)
    (C : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ) (N : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ)
    (M : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ) (harc : ∀ s i, ContDiff ℝ ∞ (A s i))
    (hframe : ∀ s i, ContDiff ℝ ∞ (N s i))
    (H : ∀ s, ∃ T : FramedTangleB a c, T.IsReparamOf w h (A s) (C s) (N s) (M s))
    (hA : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => A p.1 i p.2)
    (hC : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 j p.2)
    (hN : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => N p.1 i p.2)
    (hM : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => M p.1 j p.2) :
    IsSmoothFamily fun s =>
      mkOfReparam w h (A s) (C s) (N s) (M s) (harc s) (hframe s) (H s) :=
  ⟨TangleB.IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) hA hC, hN, hM⟩

/-- Concatenating two smooth families of framed tangles: if the family `F` ends, up to
reparametrisation, where the family `G` starts, then some smooth family starts at `F 0` and ends,
up to reparametrisation, at `G 1`; it has fixed end points if `F` and `G` have. -/
theorem IsSmoothFamily.exists_concat {F G : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F)
    (hG : IsSmoothFamily G) (hR : (F 1).IsReparam (G 0)) :
    ∃ H : ℝ → FramedTangleB a c, IsSmoothFamily H ∧ H 0 = F 0 ∧ (H 1).IsReparam (G 1) ∧
      (TangleB.HasFixedEnds (fun s => (F s).toTangleB) →
        TangleB.HasFixedEnds (fun s => (G s).toTangleB) →
        TangleB.HasFixedEnds fun s => (H s).toTangleB) := by
  obtain ⟨σ, τ, φ, ψ, hR, hRA, hRC⟩ := hR
  have hρ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hFw : ∀ s s', (F s).width = (F s').width := fun s s' => hF.1.width_eq s s'
  have hFh : ∀ s s', (F s).height = (F s').height := fun s s' => hF.1.height_eq s s'
  have hGw : ∀ s s', (G s).width = (G s').width := fun s s' => hG.1.width_eq s s'
  have hGh : ∀ s s', (G s).height = (G s').height := fun s s' => hG.1.height_eq s s'
  -- the inverse parameter changes
  have hφ' : ∀ i, TangleB.IsIncrDiffeo (Function.invFun (φ i)) := fun i =>
    (hR.arc_diffeo i).invFun
  have hψ' : ∀ j, TangleB.IsIncrDiffeo (Function.invFun (ψ j)) := fun j =>
    (hR.circle_diffeo j).invFun
  have hφ0 : ∀ i, Function.invFun (φ i) 0 = 0 := fun i =>
    (hR.arc_diffeo i).invFun_zero (hR.arc_zero i)
  have hφ1 : ∀ i, Function.invFun (φ i) 1 = 1 := fun i => by
    conv_lhs => rw [← hR.arc_one i]
    exact (hR.arc_diffeo i).invFun_apply 1
  -- the component maps and the framing fields of the concatenated family
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ, ∀ s i t, A' s i t =
      (F (Real.smoothTransition (2 * s))).arc i t +
      ((G (Real.smoothTransition (2 * s - 1))).arc (σ i) (Function.invFun (φ i) t) -
        (G 0).arc (σ i) (Function.invFun (φ i) t)) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ, ∀ s j t, C' s j t =
      (F (Real.smoothTransition (2 * s))).circle j t +
      ((G (Real.smoothTransition (2 * s - 1))).circle (τ j) (Function.invFun (ψ j) t) -
        (G 0).circle (τ j) (Function.invFun (ψ j) t)) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ, ∀ s i t, N' s i t =
      (F (Real.smoothTransition (2 * s))).arcFrame i t +
      ((G (Real.smoothTransition (2 * s - 1))).arcFrame (σ i) (Function.invFun (φ i) t) -
        (G 0).arcFrame (σ i) (Function.invFun (φ i) t)) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ, ∀ s j t, M' s j t =
      (F (Real.smoothTransition (2 * s))).circleFrame j t +
      ((G (Real.smoothTransition (2 * s - 1))).circleFrame (τ j) (Function.invFun (ψ j) t) -
        (G 0).circleFrame (τ j) (Function.invFun (ψ j) t)) := ⟨_, fun _ _ _ => rfl⟩
  -- where `F` ends and `G` starts
  have hcorr : ∀ i : Fin a, ∀ t ∈ Icc (0 : ℝ) 1,
      (G 0).arc (σ i) (Function.invFun (φ i) t) = (F 1).arc i t := by
    intro i t ht
    rw [hR.arc_eq i ((hφ' i).mem_Icc (hφ0 i) (hφ1 i) ht), (hR.arc_diffeo i).apply_invFun]
  have hcorrN : ∀ i : Fin a, ∀ t ∈ Icc (0 : ℝ) 1,
      (G 0).arcFrame (σ i) (Function.invFun (φ i) t) = (F 1).arcFrame i t := by
    intro i t ht
    rw [hRA i _ ((hφ' i).mem_Icc (hφ0 i) (hφ1 i) ht), (hR.arc_diffeo i).apply_invFun]
  have hcirc : ∀ (j : Fin c) (t : ℝ),
      (G 0).circle (τ j) (Function.invFun (ψ j) t) = (F 1).circle j t := by
    intro j t
    rw [hR.circle_eq j, (hR.circle_diffeo j).apply_invFun]
  have hcircM : ∀ (j : Fin c) (t : ℝ),
      (G 0).circleFrame (τ j) (Function.invFun (ψ j) t) = (F 1).circleFrame j t := by
    intro j t
    rw [hRC j, (hR.circle_diffeo j).apply_invFun]
  -- joint smoothness
  have h_a : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (2 * p.1) :=
    hρ.comp (contDiff_const.mul contDiff_fst)
  have h_b : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (2 * p.1 - 1) :=
    hρ.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have joint : ∀ {X Y : ℝ → ℝ → ℝ × ℝ × ℝ} {χ : ℝ → ℝ},
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => X p.1 p.2) → ContDiff ℝ ∞ (fun p : ℝ × ℝ => Y p.1 p.2) →
      ContDiff ℝ ∞ χ → ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        X (Real.smoothTransition (2 * p.1)) p.2 +
          (Y (Real.smoothTransition (2 * p.1 - 1)) (χ p.2) - Y 0 (χ p.2)) := by
    intro X Y χ hX hY hχ
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => χ p.2 := hχ.comp contDiff_snd
    exact (hX.comp (h_a.prodMk contDiff_snd)).add
      ((hY.comp (h_b.prodMk h2)).sub (hY.comp (contDiff_const.prodMk h2)))
  have hA'j : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => A' p.1 i p.2 := by
    intro i
    rw [show (fun p : ℝ × ℝ => A' p.1 i p.2) = _ from funext fun p => hA' _ _ _]
    exact joint (X := fun s t => (F s).arc i t) (Y := fun s t => (G s).arc (σ i) t)
      (hF.1.contDiff_arc i) (hG.1.contDiff_arc (σ i)) (hφ' i).contDiff
  have hC'j : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => C' p.1 j p.2 := by
    intro j
    rw [show (fun p : ℝ × ℝ => C' p.1 j p.2) = _ from funext fun p => hC' _ _ _]
    exact joint (X := fun s t => (F s).circle j t) (Y := fun s t => (G s).circle (τ j) t)
      (hF.1.contDiff_circle j) (hG.1.contDiff_circle (τ j)) (hψ' j).contDiff
  have hN'j : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => N' p.1 i p.2 := by
    intro i
    rw [show (fun p : ℝ × ℝ => N' p.1 i p.2) = _ from funext fun p => hN' _ _ _]
    exact joint (X := fun s t => (F s).arcFrame i t) (Y := fun s t => (G s).arcFrame (σ i) t)
      (hF.contDiff_arcFrame i) (hG.contDiff_arcFrame (σ i)) (hφ' i).contDiff
  have hM'j : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => M' p.1 j p.2 := by
    intro j
    rw [show (fun p : ℝ × ℝ => M' p.1 j p.2) = _ from funext fun p => hM' _ _ _]
    exact joint (X := fun s t => (F s).circleFrame j t)
      (Y := fun s t => (G s).circleFrame (τ j) t)
      (hF.contDiff_circleFrame j) (hG.contDiff_circleFrame (τ j)) (hψ' j).contDiff
  have harc : ∀ s i, ContDiff ℝ ∞ (A' s i) := fun s i =>
    (hA'j i).comp (contDiff_const.prodMk contDiff_id)
  have hframe : ∀ s i, ContDiff ℝ ∞ (N' s i) := fun s i =>
    (hN'j i).comp (contDiff_const.prodMk contDiff_id)
  -- in the first half of the time the family runs through `F`
  have early : ∀ s : ℝ, s ≤ 1 / 2 →
      (F (Real.smoothTransition (2 * s))).IsReparamOf (F 0).width (F 0).height (A' s) (C' s)
        (N' s) (M' s) := by
    intro s hs
    have hb0 : Real.smoothTransition (2 * s - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    refine ⟨Equiv.refl _, Equiv.refl _, fun _ t => t, fun _ t => t, hFw _ _, hFh _ _,
      fun i => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun t _ => ⟨?_, ?_⟩⟩,
      fun j => ⟨TangleB.isIncrDiffeo_id, fun _ => rfl, fun t => ⟨?_, ?_⟩⟩⟩
    · rw [Equiv.refl_apply, hA', hb0, sub_self, add_zero]
    · rw [Equiv.refl_apply, hN', hb0, sub_self, add_zero]
    · rw [Equiv.refl_apply, hC', hb0, sub_self, add_zero]
    · rw [Equiv.refl_apply, hM', hb0, sub_self, add_zero]
  -- in the second half it runs through `G`, reparametrised
  have late : ∀ s : ℝ, 1 / 2 ≤ s →
      (G (Real.smoothTransition (2 * s - 1))).IsReparamOf (F 0).width (F 0).height (A' s)
        (C' s) (N' s) (M' s) := by
    intro s hs
    have ha1 : Real.smoothTransition (2 * s) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    refine ⟨σ.symm, τ.symm, fun k => Function.invFun (φ (σ.symm k)),
      fun l => Function.invFun (ψ (τ.symm l)),
      (hGw _ 0).trans (hR.width_eq.symm.trans (hFw 1 0)),
      (hGh _ 0).trans (hR.height_eq.symm.trans (hFh 1 0)),
      fun k => ⟨hφ' _, hφ0 _, hφ1 _, fun t ht => ⟨?_, ?_⟩⟩,
      fun l => ⟨hψ' _, (hR.circle_diffeo _).invFun_add_one (hR.circle_add_one _),
        fun t => ⟨?_, ?_⟩⟩⟩
    · rw [hA', ha1, hcorr _ t ht, Equiv.apply_symm_apply]
      abel
    · rw [hN', ha1, hcorrN _ t ht, Equiv.apply_symm_apply]
      abel
    · rw [hC', ha1, hcirc _ t, Equiv.apply_symm_apply]
      abel
    · rw [hM', ha1, hcircM _ t, Equiv.apply_symm_apply]
      abel
  have H : ∀ s, ∃ T : FramedTangleB a c,
      T.IsReparamOf (F 0).width (F 0).height (A' s) (C' s) (N' s) (M' s) := by
    intro s
    rcases le_total s (1 / 2) with hs | hs
    · exact ⟨_, early s hs⟩
    · exact ⟨_, late s hs⟩
  -- the member at parameter `0` is `F 0`
  have e1 : Real.smoothTransition (2 * 0) = 0 := by
    rw [mul_zero, Real.smoothTransition.zero]
  have e2 : Real.smoothTransition (2 * 0 - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  -- the member at parameter `1` is a reparametrisation of `G 1`
  have e3 : Real.smoothTransition (2 * 1 - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have key1 : (G 1).IsReparamOf (F 0).width (F 0).height (A' 1) (C' 1) (N' 1) (M' 1) := by
    have h := late 1 (by norm_num)
    rw [e3] at h
    exact h
  refine ⟨fun s => mkOfReparam (F 0).width (F 0).height (A' s) (C' s) (N' s) (M' s) (harc s)
      (hframe s) (H s),
    isSmoothFamily_mkOfReparam A' C' N' M' harc hframe H hA'j hC'j hN'j hM'j, ?_, ?_, ?_⟩
  · refine ext_of (TangleB.ext_of rfl rfl (fun i t => ?_) (fun j t => ?_)) (fun i t => ?_)
      (fun j t => ?_)
    · show A' 0 i t = _
      rw [hA', e1, e2, sub_self, add_zero]
    · show C' 0 j t = _
      rw [hC', e1, e2, sub_self, add_zero]
    · show N' 0 i t = _
      rw [hN', e1, e2, sub_self, add_zero]
    · show M' 0 j t = _
      rw [hM', e1, e2, sub_self, add_zero]
  · exact (isReparam_mkOfReparam (harc 1) (hframe 1) (H 1) key1).symm
  · intro hE hE'
    have end0 : ∀ s i, A' s i 0 = (F 0).arc i 0 := by
      intro s i
      rw [hA', hφ0]
      have h1 : (G (Real.smoothTransition (2 * s - 1))).arc (σ i) 0 = (G 0).arc (σ i) 0 :=
        hE'.arc_zero _ 0 (σ i)
      have h2 : (F (Real.smoothTransition (2 * s))).arc i 0 = (F 0).arc i 0 :=
        hE.arc_zero _ 0 i
      rw [h1, sub_self, add_zero, h2]
    have end1 : ∀ s i, A' s i 1 = (F 0).arc i 1 := by
      intro s i
      rw [hA', hφ1]
      have h1 : (G (Real.smoothTransition (2 * s - 1))).arc (σ i) 1 = (G 0).arc (σ i) 1 :=
        hE'.arc_one _ 0 (σ i)
      have h2 : (F (Real.smoothTransition (2 * s))).arc i 1 = (F 0).arc i 1 :=
        hE.arc_one _ 0 i
      rw [h1, sub_self, add_zero, h2]
    exact TangleB.HasFixedEnds.of_forall (fun s i => (end0 s i).trans (end0 0 i).symm)
      (fun s i => (end1 s i).trans (end1 0 i).symm)

/-! ### Fixed-end isotopy -/

/-- A reparametrisation of a framed tangle is fixed-end isotopic to it. -/
theorem IsReparam.fixedEndIsotopic {T T' : FramedTangleB a c} (h : T.IsReparam T') :
    T.FixedEndIsotopic T' :=
  ⟨fun _ => T, isSmoothFamily_const T, TangleB.hasFixedEnds_const T.toTangleB, IsReparam.refl T,
    h⟩

/-- Every framed tangle is fixed-end isotopic to itself. -/
theorem FixedEndIsotopic.refl (T : FramedTangleB a c) : T.FixedEndIsotopic T :=
  (IsReparam.refl T).fixedEndIsotopic

/-- Fixed-end isotopy of framed tangles is symmetric. -/
theorem FixedEndIsotopic.symm {T T' : FramedTangleB a c} (h : T.FixedEndIsotopic T') :
    T'.FixedEndIsotopic T := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  refine ⟨fun s => F (1 - s), hF.comp (contDiff_const.sub contDiff_id),
    TangleB.HasFixedEnds.comp hE _, ?_, ?_⟩
  · show T'.IsReparam (F (1 - 0))
    rw [sub_zero]
    exact h1.symm
  · show (F (1 - 1)).IsReparam T
    rw [sub_self]
    exact h0.symm

/-- Fixed-end isotopy of framed tangles is transitive. -/
theorem FixedEndIsotopic.trans {T T' T'' : FramedTangleB a c} (h₁ : T.FixedEndIsotopic T')
    (h₂ : T'.FixedEndIsotopic T'') : T.FixedEndIsotopic T'' := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h₁
  obtain ⟨G, hG, hE', h0', h1'⟩ := h₂
  obtain ⟨H, hH, hH0, hH1, hHE⟩ := hF.exists_concat hG (h1.trans h0')
  refine ⟨H, hH, hHE hE hE', ?_, hH1.trans h1'⟩
  rw [hH0]
  exact h0

/-- Fixed-end isotopy is an equivalence relation on the framed tangles with given numbers of
components. -/
theorem fixedEndIsotopic_equivalence : Equivalence (FixedEndIsotopic (a := a) (c := c)) :=
  ⟨FixedEndIsotopic.refl, FixedEndIsotopic.symm, FixedEndIsotopic.trans⟩

/-- Rescaling two fixed-end isotopic framed tangles in the same way gives fixed-end isotopic
framed tangles. -/
theorem FixedEndIsotopic.rescale {T T' : FramedTangleB a c} (h : T.FixedEndIsotopic T')
    {f g : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f) (hg : TangleB.IsIncrDiffeo g) (hf0 : f 0 = 0)
    (hg0 : g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).FixedEndIsotopic (T'.rescale f g hf hg hf0 hg0) := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  exact ⟨fun s => (F s).rescale f g hf hg hf0 hg0, hF.rescale hf hg hf0 hg0,
    TangleB.HasFixedEnds.rescale hE hf hg hf0 hg0, h0.rescale hf hg hf0 hg0,
    h1.rescale hf hg hf0 hg0⟩

/-! ### Isotopy -/

/-- Fixed-end isotopic framed tangles are isotopic. -/
theorem FixedEndIsotopic.isotopic {T T' : FramedTangleB a c} (h : T.FixedEndIsotopic T') :
    T.IsotopicB T' :=
  ⟨T, IsRescaling.refl T, h⟩

/-- A rescaling of a framed tangle is isotopic to it. -/
theorem IsRescaling.isotopic {T T' : FramedTangleB a c} (h : T.IsRescaling T') : T.IsotopicB T' :=
  ⟨T', h, FixedEndIsotopic.refl T'⟩

/-- Every framed tangle is isotopic to itself. -/
theorem IsotopicB.refl (T : FramedTangleB a c) : T.IsotopicB T :=
  (FixedEndIsotopic.refl T).isotopic

/-- Isotopy of framed tangles is symmetric. -/
theorem IsotopicB.symm {T T' : FramedTangleB a c} (h : T.IsotopicB T') : T'.IsotopicB T := by
  obtain ⟨T₁, hr, hfe⟩ := h
  obtain ⟨f, g, hf, hg, hf0, hg0, rfl⟩ := hr.exists_eq_rescale
  have hf0' := hf.invFun_zero hf0
  have hg0' := hg.invFun_zero hg0
  refine ⟨T'.rescale (Function.invFun f) (Function.invFun g) hf.invFun hg.invFun hf0' hg0',
    isRescaling_rescale T' hf.invFun hg.invFun hf0' hg0', ?_⟩
  have h2 := hfe.symm.rescale hf.invFun hg.invFun hf0' hg0'
  rwa [rescale_rescale_invFun] at h2

/-- Isotopy of framed tangles is transitive. -/
theorem IsotopicB.trans {T T' T'' : FramedTangleB a c} (h₁ : T.IsotopicB T')
    (h₂ : T'.IsotopicB T'') : T.IsotopicB T'' := by
  obtain ⟨T₁, hr₁, hfe₁⟩ := h₁
  obtain ⟨T₂, hr₂, hfe₂⟩ := h₂
  obtain ⟨f, g, hf, hg, hf0, hg0, rfl⟩ := hr₂.exists_eq_rescale
  exact ⟨T₁.rescale f g hf hg hf0 hg0, hr₁.trans (isRescaling_rescale T₁ hf hg hf0 hg0),
    (hfe₁.rescale hf hg hf0 hg0).trans hfe₂⟩

/-- Isotopy is an equivalence relation on the framed tangles with given numbers of
components. -/
theorem isotopic_equivalence : Equivalence (IsotopicB (a := a) (c := c)) :=
  ⟨IsotopicB.refl, IsotopicB.symm, IsotopicB.trans⟩

/-! ### Isotopy with free ends -/

/-- Isotopic framed tangles are isotopic with free ends. -/
theorem IsotopicB.freeEndIsotopic {T T' : FramedTangleB a c} (h : T.IsotopicB T') :
    T.FreeEndIsotopic T' := by
  obtain ⟨T₁, hr, F, hF, -, h0, h1⟩ := h
  exact ⟨T₁, hr, F, hF, h0, h1⟩

/-- Every framed tangle is isotopic with free ends to itself. -/
theorem FreeEndIsotopic.refl (T : FramedTangleB a c) : T.FreeEndIsotopic T :=
  (IsotopicB.refl T).freeEndIsotopic

/-- Isotopy with free ends of framed tangles is symmetric. -/
theorem FreeEndIsotopic.symm {T T' : FramedTangleB a c} (h : T.FreeEndIsotopic T') :
    T'.FreeEndIsotopic T := by
  obtain ⟨T₁, hr, F, hF, h0, h1⟩ := h
  obtain ⟨f, g, hf, hg, hf0, hg0, rfl⟩ := hr.exists_eq_rescale
  have hf0' := hf.invFun_zero hf0
  have hg0' := hg.invFun_zero hg0
  refine ⟨T'.rescale (Function.invFun f) (Function.invFun g) hf.invFun hg.invFun hf0' hg0',
    isRescaling_rescale T' hf.invFun hg.invFun hf0' hg0',
    fun s => (F (1 - s)).rescale (Function.invFun f) (Function.invFun g) hf.invFun hg.invFun
      hf0' hg0',
    (hF.comp (contDiff_const.sub contDiff_id)).rescale hf.invFun hg.invFun hf0' hg0', ?_, ?_⟩
  · have h2 := h1.symm.rescale hf.invFun hg.invFun hf0' hg0'
    rw [← sub_zero (1 : ℝ)] at h2
    exact h2
  · have h2 := h0.symm.rescale hf.invFun hg.invFun hf0' hg0'
    rw [rescale_rescale_invFun, ← sub_self (1 : ℝ)] at h2
    exact h2

/-- Isotopy with free ends of framed tangles is transitive. -/
theorem FreeEndIsotopic.trans {T T' T'' : FramedTangleB a c} (h₁ : T.FreeEndIsotopic T')
    (h₂ : T'.FreeEndIsotopic T'') : T.FreeEndIsotopic T'' := by
  obtain ⟨T₁, hr₁, F, hF, h0, h1⟩ := h₁
  obtain ⟨T₂, hr₂, G, hG, h0', h1'⟩ := h₂
  obtain ⟨f, g, hf, hg, hf0, hg0, rfl⟩ := hr₂.exists_eq_rescale
  obtain ⟨H, hH, hH0, hH1, -⟩ :=
    (hF.rescale hf hg hf0 hg0).exists_concat hG ((h1.rescale hf hg hf0 hg0).trans h0')
  refine ⟨T₁.rescale f g hf hg hf0 hg0, hr₁.trans (isRescaling_rescale T₁ hf hg hf0 hg0), H, hH,
    ?_, hH1.trans h1'⟩
  rw [hH0]
  exact h0.rescale hf hg hf0 hg0

/-- Isotopy with free ends is an equivalence relation on the framed tangles with given numbers
of components. -/
theorem freeEndIsotopic_equivalence : Equivalence (FreeEndIsotopic (a := a) (c := c)) :=
  ⟨FreeEndIsotopic.refl, FreeEndIsotopic.symm, FreeEndIsotopic.trans⟩

/-! ### Invariance of the blackboard framing, continuity of the framing in a family -/

/-- A reparametrisation of a framed tangle in the blackboard framing is in the blackboard
framing. -/
theorem IsReparam.isBlackboard {T T' : FramedTangleB a c} (h : T.IsReparam T')
    (hT : T.IsBlackboard) : T'.IsBlackboard := by
  obtain ⟨σ, τ, φ, ψ, h, hA, hC⟩ := h
  refine ⟨fun i' t ht => ?_, fun j' t => ?_⟩
  · obtain ⟨i, rfl⟩ := σ.surjective i'
    rw [hA i t ht]
    exact hT.1 i _ ((h.arc_diffeo i).mem_Icc (h.arc_zero i) (h.arc_one i) ht)
  · obtain ⟨j, rfl⟩ := τ.surjective j'
    rw [hC j t]
    exact hT.2 j _

/-- A rescaling of a framed tangle in the blackboard framing is in the blackboard framing. -/
theorem IsRescaling.isBlackboard {T T' : FramedTangleB a c} (h : T.IsRescaling T')
    (hT : T.IsBlackboard) : T'.IsBlackboard := by
  obtain ⟨f, g, -, hA, hC⟩ := h
  refine ⟨fun i t ht => ?_, fun j t => ?_⟩
  · rw [hA i t, hT.1 i t ht]
    simp
  · rw [hC j t, hT.2 j t]
    simp

/-- In a smooth family of framed tangles the framing vector at a given parameter of a given arc
depends continuously on the parameter of the family. -/
theorem IsSmoothFamily.continuous_arcFrame {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F)
    (i : Fin a) (t : ℝ) : Continuous fun s => (F s).arcFrame i t :=
  (hF.contDiff_arcFrame i).continuous.comp (continuous_id.prodMk continuous_const)

/-- In a smooth family of framed tangles the framing vector at a given parameter of a given
closed component depends continuously on the parameter of the family. -/
theorem IsSmoothFamily.continuous_circleFrame {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F)
    (j : Fin c) (t : ℝ) : Continuous fun s => (F s).circleFrame j t :=
  (hF.contDiff_circleFrame j).continuous.comp (continuous_id.prodMk continuous_const)

/-! ### Changing the framing of a fixed tangle -/

/-- Two framings of the same tangle that are joined by a segment of nowhere tangent fields give
fixed-end isotopic framed tangles. -/
theorem fixedEndIsotopic_of_segment {T T' : FramedTangleB a c} (h : T.toTangleB = T'.toTangleB)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      T.arcFrame i t + s • (T'.arcFrame i t - T.arcFrame i t) ≠ r • deriv (T.arc i) t)
    (hcircle : ∀ j t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      T.circleFrame j t + s • (T'.circleFrame j t - T.circleFrame j t) ≠
        r • deriv (T.circle j) t) :
    T.FixedEndIsotopic T' := by
  have hmem : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hρ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  let F : ℝ → FramedTangleB a c := fun s =>
    { T.toTangleB with
      arcFrame := fun i t =>
        T.arcFrame i t + Real.smoothTransition s • (T'.arcFrame i t - T.arcFrame i t)
      circleFrame := fun j t =>
        T.circleFrame j t + Real.smoothTransition s • (T'.circleFrame j t - T.circleFrame j t)
      arcFrame_not_tangent := fun i t ht r => harc i t ht _ (hmem s) r
      arcFrame_zero := fun i => by
        rw [T.arcFrame_zero, T'.arcFrame_zero, sub_self, smul_zero, add_zero]
      arcFrame_one := fun i => by
        rw [T.arcFrame_one, T'.arcFrame_one, sub_self, smul_zero, add_zero]
      arcFrame_contDiff := fun i => (T.arcFrame_contDiff i).add
        (((T'.arcFrame_contDiff i).sub (T.arcFrame_contDiff i)).const_smul _)
      circleFrame_not_tangent := fun j t r => hcircle j t _ (hmem s) r
      circleFrame_periodic := fun j t => by
        show T.circleFrame j (t + 1) + Real.smoothTransition s •
          (T'.circleFrame j (t + 1) - T.circleFrame j (t + 1)) = _
        rw [T.circleFrame_periodic j t, T'.circleFrame_periodic j t]
      circleFrame_contDiff := fun j => (T.circleFrame_contDiff j).add
        (((T'.circleFrame_contDiff j).sub (T.circleFrame_contDiff j)).const_smul _) }
  have hFA : ∀ s i t, (F s).arcFrame i t =
      T.arcFrame i t + Real.smoothTransition s • (T'.arcFrame i t - T.arcFrame i t) :=
    fun _ _ _ => rfl
  have hFC : ∀ s j t, (F s).circleFrame j t =
      T.circleFrame j t + Real.smoothTransition s • (T'.circleFrame j t - T.circleFrame j t) :=
    fun _ _ _ => rfl
  refine ⟨F, ⟨TangleB.isSmoothFamily_const T.toTangleB, fun i => ?_, fun j => ?_⟩,
    TangleB.hasFixedEnds_const T.toTangleB, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => T.arcFrame i p.2 :=
      (T.arcFrame_contDiff i).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => T'.arcFrame i p.2 :=
      (T'.arcFrame_contDiff i).comp contDiff_snd
    exact h1.add ((hρ.comp contDiff_fst).smul (h2.sub h1))
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => T.circleFrame j p.2 :=
      (T.circleFrame_contDiff j).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => T'.circleFrame j p.2 :=
      (T'.circleFrame_contDiff j).comp contDiff_snd
    exact h1.add ((hρ.comp contDiff_fst).smul (h2.sub h1))
  · refine isReparam_of_eqOn rfl rfl (fun _ _ _ => rfl) (fun _ _ => rfl) (fun i t _ => ?_)
      (fun j t => ?_)
    · rw [hFA, Real.smoothTransition.zero, zero_smul, add_zero]
    · rw [hFC, Real.smoothTransition.zero, zero_smul, add_zero]
  · refine isReparam_of_eqOn (congrArg TangleB.width h) (congrArg TangleB.height h)
      (fun i t _ => congrArg (fun S : TangleB a c => S.arc i t) h.symm)
      (fun j t => congrArg (fun S : TangleB a c => S.circle j t) h.symm) (fun i t _ => ?_)
      (fun j t => ?_)
    · rw [hFA, Real.smoothTransition.one, one_smul, add_sub_cancel]
    · rw [hFC, Real.smoothTransition.one, one_smul, add_sub_cancel]

/-- Two framings of the same tangle that have, at every point, the same normal direction give
fixed-end isotopic framed tangles: the framing vectors of the second are positive multiples of
those of the first, up to multiples of the velocity. -/
theorem fixedEndIsotopic_of_eq_smul_add {T T' : FramedTangleB a c} (h : T.toTangleB = T'.toTangleB)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ l r : ℝ, 0 < l ∧
      T'.arcFrame i t = l • T.arcFrame i t + r • deriv (T.arc i) t)
    (hcircle : ∀ j t, ∃ l r : ℝ, 0 < l ∧
      T'.circleFrame j t = l • T.circleFrame j t + r • deriv (T.circle j) t) :
    T.FixedEndIsotopic T' := by
  have key : ∀ (ν ν' v : ℝ × ℝ × ℝ) (l r : ℝ), 0 < l → ν' = l • ν + r • v →
      (∀ q : ℝ, ν ≠ q • v) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ q : ℝ, ν + s • (ν' - ν) ≠ q • v := by
    intro ν ν' v l r hl hν' hν s hs q hq
    have hpos : 0 < 1 - s + s * l := by
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · nlinarith [hs.2, mul_pos h0 hl]
    refine hν ((q - s * r) / (1 - s + s * l)) ?_
    have e : (1 - s + s * l) • ν = (q - s * r) • v := by
      have : ν + s • (ν' - ν) = (1 - s + s * l) • ν + (s * r) • v := by
        rw [hν']
        module
      rw [this] at hq
      have h3 : (1 - s + s * l) • ν = q • v - (s * r) • v := eq_sub_of_add_eq hq
      rw [h3]
      module
    rw [div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  refine fixedEndIsotopic_of_segment h (fun i t ht => ?_) (fun j t => ?_)
  · obtain ⟨l, r, hl, he⟩ := harc i t ht
    exact key _ _ _ l r hl he (T.arcFrame_not_tangent i t ht)
  · obtain ⟨l, r, hl, he⟩ := hcircle j t
    exact key _ _ _ l r hl he (T.circleFrame_not_tangent j t)

/-! ### Blackboard framings along a family of tangles -/

/-- The blackboard framings of the members of a smooth family of tangles, none of which has a
velocity parallel to the `y`-axis, form a smooth family of framed tangles. -/
theorem isSmoothFamily_blackboard {F : ℝ → TangleB a c} (hF : TangleB.IsSmoothFamily F)
    (harc : ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv ((F s).arc i) t).1 ≠ 0 ∨ (deriv ((F s).arc i) t).2.2 ≠ 0)
    (hcircle : ∀ s j t, (deriv ((F s).circle j) t).1 ≠ 0 ∨ (deriv ((F s).circle j) t).2.2 ≠ 0) :
    IsSmoothFamily fun s => blackboard (F s) (harc s) (hcircle s) :=
  ⟨hF, fun _ => contDiff_const, fun _ => contDiff_const⟩

/-- A smooth family of tangles with fixed end points, none of which has a velocity parallel to
the `y`-axis, gives a fixed-end isotopy between the blackboard framings of its members at the
parameters `0` and `1`. -/
theorem fixedEndIsotopic_blackboard {F : ℝ → TangleB a c} (hF : TangleB.IsSmoothFamily F)
    (hE : TangleB.HasFixedEnds F)
    (harc : ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv ((F s).arc i) t).1 ≠ 0 ∨ (deriv ((F s).arc i) t).2.2 ≠ 0)
    (hcircle : ∀ s j t, (deriv ((F s).circle j) t).1 ≠ 0 ∨ (deriv ((F s).circle j) t).2.2 ≠ 0) :
    (blackboard (F 0) (harc 0) (hcircle 0)).FixedEndIsotopic
      (blackboard (F 1) (harc 1) (hcircle 1)) :=
  ⟨fun s => blackboard (F s) (harc s) (hcircle s), isSmoothFamily_blackboard hF harc hcircle, hE,
    IsReparam.refl _, IsReparam.refl _⟩

/-! ### Rescaling to height one -/

/-- A rescaled framed tangle is isotopic to the framed tangle. -/
theorem isotopic_rescale (T : FramedTangleB a c) {f g : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f)
    (hg : TangleB.IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    T.IsotopicB (T.rescale f g hf hg hf0 hg0) :=
  (isRescaling_rescale T hf hg hf0 hg0).isotopic

/-- Multiplication by a positive number is an increasing diffeomorphism of the line. -/
theorem isIncrDiffeo_const_mul {r : ℝ} (hr : 0 < r) : TangleB.IsIncrDiffeo fun x : ℝ => r * x :=
  ⟨contDiff_const.mul contDiff_id, fun t => by simpa using hr, fun y => ⟨y / r, by field_simp⟩⟩

/-- Every framed tangle is isotopic to a framed tangle in a box of height one, its image under
the affine rescaling `(x, y, z) ↦ (x, y, z / h)` of the box of height `h`, which divides the
third coordinate of the points and of the framing vectors by `h`. -/
theorem exists_isotopic_height_eq_one (T : FramedTangleB a c) :
    ∃ T' : FramedTangleB a c, T.IsotopicB T' ∧ T'.width = T.width ∧ T'.height = 1 ∧
      (∀ i t, T'.arc i t = ((T.arc i t).1, (T.arc i t).2.1, (T.arc i t).2.2 / T.height)) ∧
      (∀ i t, T'.arcFrame i t =
        ((T.arcFrame i t).1, (T.arcFrame i t).2.1, (T.arcFrame i t).2.2 / T.height)) ∧
      (∀ j t, T'.circle j t =
        ((T.circle j t).1, (T.circle j t).2.1, (T.circle j t).2.2 / T.height)) ∧
      ∀ j t, T'.circleFrame j t =
        ((T.circleFrame j t).1, (T.circleFrame j t).2.1, (T.circleFrame j t).2.2 / T.height) := by
  have hh : 0 < T.height⁻¹ := inv_pos.2 T.height_pos
  have hd : ∀ x : ℝ, deriv (fun z : ℝ => T.height⁻¹ * z) x = T.height⁻¹ := fun x => by simp
  have hid : ∀ x : ℝ, deriv (fun z : ℝ => z) x = 1 := fun x => by simp
  refine ⟨T.rescale (fun x => x) (fun z => T.height⁻¹ * z) TangleB.isIncrDiffeo_id
    (isIncrDiffeo_const_mul hh) rfl (mul_zero _), isotopic_rescale T _ _ _ _, rfl,
    inv_mul_cancel₀ T.height_pos.ne', fun i t => ?_, fun i t => ?_, fun j t => ?_, fun j t => ?_⟩
  · show ((T.arc i t).1, (T.arc i t).2.1, T.height⁻¹ * (T.arc i t).2.2) = _
    rw [div_eq_inv_mul]
  · show (deriv (fun z : ℝ => z) (T.arc i t).1 * (T.arcFrame i t).1, (T.arcFrame i t).2.1,
      deriv (fun z : ℝ => T.height⁻¹ * z) (T.arc i t).2.2 * (T.arcFrame i t).2.2) = _
    rw [hd, hid, one_mul, div_eq_inv_mul]
  · show ((T.circle j t).1, (T.circle j t).2.1, T.height⁻¹ * (T.circle j t).2.2) = _
    rw [div_eq_inv_mul]
  · show (deriv (fun z : ℝ => z) (T.circle j t).1 * (T.circleFrame j t).1,
      (T.circleFrame j t).2.1,
      deriv (fun z : ℝ => T.height⁻¹ * z) (T.circle j t).2.2 * (T.circleFrame j t).2.2) = _
    rw [hd, hid, one_mul, div_eq_inv_mul]

/-! ### Ambient isotopies -/

/-- The derivative in the space variable of a stage of a jointly smooth family of maps of space
is a partial derivative of the family. -/
theorem fderiv_stage_apply {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) (u : ℝ) (x v : ℝ × ℝ × ℝ) :
    fderiv ℝ (H u) x v = fderiv ℝ (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) (u, x) (0, v) := by
  have h := IsotopyExtension.fderiv_snd_eq_comp_inr
    (g := fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) (hH.differentiable (by simp)) u x
  have e : (fun y => (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) (u, y)) = H u := rfl
  rw [e] at h
  rw [h]
  rfl

/-- A smooth field of vectors along a smooth map, pushed forward by the differentials of the
stages of a jointly smooth family of maps of space, is smooth. -/
theorem contDiff_fderiv_stage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hH : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2)
    {ρ : E → ℝ} {γ ν : E → ℝ × ℝ × ℝ} (hρ : ContDiff ℝ ∞ ρ) (hγ : ContDiff ℝ ∞ γ)
    (hν : ContDiff ℝ ∞ ν) : ContDiff ℝ ∞ fun q => fderiv ℝ (H (ρ q)) (γ q) (ν q) := by
  have e : (fun q => fderiv ℝ (H (ρ q)) (γ q) (ν q)) = fun q =>
      fderiv ℝ (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) (ρ q, γ q) (0, ν q) :=
    funext fun q => fderiv_stage_apply hH _ _ _
  rw [e]
  have h1 : ContDiff ℝ ∞ (fderiv ℝ fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) :=
    hH.fderiv_right (by simp)
  exact (h1.comp (hρ.prodMk hγ)).clm_apply (contDiff_const.prodMk hν)

/-- The image of a framed tangle under a stage of an ambient isotopy relative to its box: the
underlying tangle is carried by the stage, and the framing vectors by its differential. -/
noncomputable def stageImage (T : FramedTangleB a c) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox T.width T.height) H) (u : ℝ) :
    FramedTangleB a c where
  toTangleB := T.toTangleB.stageImage H hH u
  arcFrame i t := fderiv ℝ (H u) (T.arc i t) (T.arcFrame i t)
  circleFrame j t := fderiv ℝ (H u) (T.circle j t) (T.circleFrame j t)
  arcFrame_not_tangent i t ht r e := by
    rw [TangleB.deriv_stageImage_arc, ← map_smul] at e
    have h0 : fderiv ℝ (H u) (T.arc i t) (T.arcFrame i t - r • deriv (T.arc i) t) = 0 := by
      rw [map_sub, e, sub_self]
    exact T.arcFrame_not_tangent i t ht r
      (sub_eq_zero.1 (TangleB.fderiv_stage_injective_of_isAmbientIsotopyRel hH u _ _ h0))
  arcFrame_zero i := by
    rw [T.arcFrame_zero i]
    exact TangleB.fderiv_apply_of_snd_snd_eq_zero T.height_pos (T.arc_zero_mem i)
      (((TangleB.contDiff_stage_of_isAmbientIsotopyRel hH u).differentiable (by simp)) _)
      (hH.2.2 u).2.1 rfl
  arcFrame_one i := by
    rw [T.arcFrame_one i]
    exact TangleB.fderiv_apply_of_snd_snd_eq_zero T.height_pos (T.arc_one_mem i)
      (((TangleB.contDiff_stage_of_isAmbientIsotopyRel hH u).differentiable (by simp)) _)
      (hH.2.2 u).2.1 rfl
  arcFrame_contDiff i :=
    contDiff_fderiv_stage hH.1 contDiff_const (T.arc_contDiff i) (T.arcFrame_contDiff i)
  circleFrame_not_tangent j t r e := by
    have h1 : HasDerivAt (T.circle j) (deriv (T.circle j) t) t :=
      (((T.circle_contDiff j).differentiable (by simp)) t).hasDerivAt
    have h2 : HasFDerivAt (H u) (fderiv ℝ (H u) (T.circle j t)) (T.circle j t) :=
      (((TangleB.contDiff_stage_of_isAmbientIsotopyRel hH u).differentiable (by simp)) _).hasFDerivAt
    have h3 : deriv ((T.toTangleB.stageImage H hH u).circle j) t =
        fderiv ℝ (H u) (T.circle j t) (deriv (T.circle j) t) := (h2.comp_hasDerivAt t h1).deriv
    rw [h3, ← map_smul] at e
    have h0 : fderiv ℝ (H u) (T.circle j t) (T.circleFrame j t - r • deriv (T.circle j) t) = 0 := by
      rw [map_sub, e, sub_self]
    exact T.circleFrame_not_tangent j t r
      (sub_eq_zero.1 (TangleB.fderiv_stage_injective_of_isAmbientIsotopyRel hH u _ _ h0))
  circleFrame_periodic j t := by
    show fderiv ℝ (H u) (T.circle j (t + 1)) (T.circleFrame j (t + 1)) = _
    rw [T.circle_periodic j t, T.circleFrame_periodic j t]
  circleFrame_contDiff j :=
    contDiff_fderiv_stage hH.1 contDiff_const (T.circle_contDiff j) (T.circleFrame_contDiff j)

/-- An ambient isotopy of `ℝ³` relative to the box of a framed tangle `T`, in the sense of
`IsotopyExtension.IsAmbientIsotopyRel`, carries `T` through a fixed-end isotopy to its image
under the final stage: the framed tangle `T'` whose components are those of `T` composed with
the final stage `H 1` and whose framing vectors are the images of those of `T` under the
differential of `H 1`. -/
theorem fixedEndIsotopic_of_isAmbientIsotopyRel (T T' : FramedTangleB a c)
    (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox T.width T.height) H)
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arc i t = H 1 (T.arc i t))
    (hcirc : ∀ j t, T'.circle j t = H 1 (T.circle j t))
    (hA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      T'.arcFrame i t = fderiv ℝ (H 1) (T.arc i t) (T.arcFrame i t))
    (hC : ∀ j t, T'.circleFrame j t = fderiv ℝ (H 1) (T.circle j t) (T.circleFrame j t)) :
    T.FixedEndIsotopic T' := by
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hfr : ∀ u, ∀ x ∈ frontier (TangleB.closedBox T.width T.height), H u x = x :=
    fun u => (hH.2.2 u).2.1
  have hz : ∀ i, T.arc i 0 ∈ frontier (TangleB.closedBox T.width T.height) := fun i =>
    TangleB.endLines_subset_frontier T.height_pos (T.arc_zero_mem i)
  have ho : ∀ i, T.arc i 1 ∈ frontier (TangleB.closedBox T.width T.height) := fun i =>
    TangleB.endLines_subset_frontier T.height_pos (T.arc_one_mem i)
  have hid : ∀ x v, fderiv ℝ (H 0) x v = v := by
    intro x v
    have e : H 0 = id := funext hH.2.1
    rw [e]
    simp
  refine ⟨fun s => T.stageImage H hH (Real.smoothTransition s),
    ⟨⟨fun s => rfl, fun s => rfl, fun i => ?_, fun j => ?_⟩, fun i => ?_, fun j => ?_⟩,
    fun s i => ?_, ?_, ?_⟩
  · exact hH.1.comp ((hσ.comp contDiff_fst).prodMk ((T.arc_contDiff i).comp contDiff_snd))
  · exact hH.1.comp ((hσ.comp contDiff_fst).prodMk ((T.circle_contDiff j).comp contDiff_snd))
  · exact contDiff_fderiv_stage hH.1 (hσ.comp contDiff_fst)
      ((T.arc_contDiff i).comp contDiff_snd) ((T.arcFrame_contDiff i).comp contDiff_snd)
  · exact contDiff_fderiv_stage hH.1 (hσ.comp contDiff_fst)
      ((T.circle_contDiff j).comp contDiff_snd) ((T.circleFrame_contDiff j).comp contDiff_snd)
  · show H _ (T.arc i 0) = H _ (T.arc i 0) ∧ H _ (T.arc i 1) = H _ (T.arc i 1)
    rw [hfr _ _ (hz i), hfr _ _ (hz i), hfr _ _ (ho i), hfr _ _ (ho i)]
    exact ⟨rfl, rfl⟩
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j t => ?_) (fun i t _ => ?_)
      (fun j t => ?_)
    · show H _ (T.arc i t) = T.arc i t
      rw [Real.smoothTransition.zero, hH.2.1]
    · show H _ (T.circle j t) = T.circle j t
      rw [Real.smoothTransition.zero, hH.2.1]
    · show fderiv ℝ (H _) (T.arc i t) (T.arcFrame i t) = T.arcFrame i t
      rw [Real.smoothTransition.zero, hid]
    · show fderiv ℝ (H _) (T.circle j t) (T.circleFrame j t) = T.circleFrame j t
      rw [Real.smoothTransition.zero, hid]
  · refine isReparam_of_eqOn hw hh (fun i t ht => ?_) (fun j t => ?_) (fun i t ht => ?_)
      (fun j t => ?_)
    · show T'.arc i t = H _ (T.arc i t)
      rw [Real.smoothTransition.one, harc i t ht]
    · show T'.circle j t = H _ (T.circle j t)
      rw [Real.smoothTransition.one, hcirc j t]
    · show T'.arcFrame i t = fderiv ℝ (H _) (T.arc i t) (T.arcFrame i t)
      rw [Real.smoothTransition.one, hA i t ht]
    · show T'.circleFrame j t = fderiv ℝ (H _) (T.circle j t) (T.circleFrame j t)
      rw [Real.smoothTransition.one, hC j t]

end FramedTangleB
