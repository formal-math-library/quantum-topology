import Canon.Lemmas.Tangle.Higher.Rectilinear
import Canon.Lemmas.Tangle.Higher.Configuration

/-!
# Moving families of framed tangles

A smooth map `γ` from the extended simplex to `ℝ^r`, bounded on the extended simplex, moves a
family of framed tangles in `ℝ^r × ℝ^e × ℝ^n`: the member over `s` is translated by `γ s`, and
its framing is carried along.  With a step function this gives families that are not constant:
paths of tangles from a tangle to its translates.

## Main definitions

* `HigherBord.Ambient.shear γ`: the map `(x, t, s) ↦ (x - γ s, t, s)` of the ambient space.
* `HigherBord.PBordSimplex.translateAlong`, `HigherTangle.TangSimplex.translateAlong`: the moving
  translates of a family.
-/

open scoped ContDiff

namespace HigherBord

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Submersivity is invariant under a smooth map `Ψ` whose derivative does not change the image
of a vector under the projection and lifts every vector. -/
theorem IsSubmersiveOnAt.preimage_of_lift {d : ℕ} {M : Set E} {G : Type*} [AddCommGroup G]
    [Module ℝ G] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {x : E} {Ψ : E → E} (hΨ : ContDiff ℝ ∞ Ψ)
    (hlift : ∀ e, ∃ e', fderiv ℝ Ψ x e' = e ∧ p e' = p e)
    (hp : ∀ e, p (fderiv ℝ Ψ x e) = p e)
    (h : IsSubmersiveOnAt d M p T (Ψ x)) : IsSubmersiveOnAt d (Ψ ⁻¹' M) p T x := by
  obtain ⟨hxM, c, F, hc, ⟨hF, hs, U, hU, hxU, hMU⟩, hmaps, hT⟩ := h
  have hfd : fderiv ℝ (F ∘ Ψ) x = (fderiv ℝ F (Ψ x)).comp (fderiv ℝ Ψ x) :=
    fderiv_comp x (hF.differentiable (by simp)).differentiableAt
      (hΨ.differentiable (by simp)).differentiableAt
  refine ⟨hxM, c, F ∘ Ψ, hc, ⟨hF.comp hΨ, ?_, Ψ ⁻¹' U, hU.preimage hΨ.continuous, hxU, ?_⟩,
    fun e he => hp e ▸ hmaps _ (by rwa [hfd] at he), ?_⟩
  · rw [hfd]
    intro y
    obtain ⟨e, he⟩ := hs y
    obtain ⟨e', he', -⟩ := hlift e
    exact ⟨e', by rw [ContinuousLinearMap.comp_apply, he', he]⟩
  · rw [← Set.preimage_inter, hMU]
    rfl
  · intro w hw
    obtain ⟨e, he, hpe⟩ := hT w hw
    obtain ⟨e', he', hpe'⟩ := hlift e
    exact ⟨e', by rw [hfd, ContinuousLinearMap.comp_apply, he', he], hpe'.trans hpe⟩

end Lift

section Shear

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- The map `(x, t, s) ↦ (x - γ s, t, s)` of the ambient space `ℝ^r × ℝ^d × ℝ^(l+1)`. -/
def Ambient.shear (d : ℕ) (γ : (Fin (l + 1) → ℝ) → Fin r → ℝ) (e : Ambient r d l) :
    Ambient r d l :=
  (e.1 - γ e.2.2, e.2.1, e.2.2)

/-- The shear along a smooth map is smooth. -/
theorem Ambient.contDiff_shear {γ : (Fin (l + 1) → ℝ) → Fin r → ℝ} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (Ambient.shear d γ) :=
  (contDiff_fst.sub (hγ.comp (contDiff_snd.comp contDiff_snd))).prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd))

/-- The derivative of the shear lifts every vector without changing its box and simplex
components. -/
theorem Ambient.exists_fderiv_shear_eq {γ : (Fin (l + 1) → ℝ) → Fin r → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (x e : Ambient r d l) :
    ∃ e' : Ambient r d l, fderiv ℝ (Ambient.shear d γ) x e' = e ∧ e'.2 = e.2 := by
  have hγd : HasFDerivAt γ (fderiv ℝ γ x.2.2) x.2.2 :=
    (hγ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (fun z : Ambient r d l => γ z.2.2)
      ((fderiv ℝ γ x.2.2).comp ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ))))) x :=
    hγd.comp x (hasFDerivAt_snd.comp x hasFDerivAt_snd)
  have h2 : HasFDerivAt (Ambient.shear d γ)
      (((ContinuousLinearMap.fst ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ))) -
        (fderiv ℝ γ x.2.2).comp ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ))))).prod
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))) x :=
    (hasFDerivAt_fst.sub h1).prodMk hasFDerivAt_snd
  refine ⟨(e.1 + fderiv ℝ γ x.2.2 e.2.2, e.2), ?_, rfl⟩
  rw [h2.fderiv]
  simp

/-- The derivative of the shear does not change the box and simplex coordinates. -/
theorem Ambient.snd_fderiv_shear {γ : (Fin (l + 1) → ℝ) → Fin r → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (x e : Ambient r d l) : (fderiv ℝ (Ambient.shear d γ) x e).2 = e.2 := by
  have h1 := ((Ambient.contDiff_shear (d := d) hγ).differentiable (by simp) x).hasFDerivAt.snd
  exact (congrArg (fun L => L e) (h1.unique hasFDerivAt_snd) :)

/-- The map `(x, t, s) ↦ (x - γ s, t, s)` of the total space is continuous. -/
theorem Total.continuous_shear {γ : (Fin (l + 1) → ℝ) → Fin r → ℝ} (hγ : Continuous γ) :
    Continuous fun x : Total r d l => ((x.1 - γ x.2.2.1, x.2) : Total r d l) :=
  (continuous_fst.sub (hγ.comp (continuous_subtype_val.comp
    (continuous_snd.comp continuous_snd)))).prodMk continuous_snd

/-- The image in the ambient space of a moving translate of a subset of the total space is the
preimage of the image under the shear. -/
theorem Total.image_shear (γ : (Fin (l + 1) → ℝ) → Fin r → ℝ) (M : Set (Total r d l)) :
    Total.toAmbient '' {x : Total r d l | (x.1 - γ x.2.2.1, x.2) ∈ M} =
      Ambient.shear d γ ⁻¹' (Total.toAmbient '' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x.1 - γ x.2.2.1, x.2), hx, rfl⟩
  · rintro ⟨y, hy, hye⟩
    have h1 : y.1 = e.1 - γ e.2.2 := congrArg Prod.fst hye
    have h2 : y.2.1 = e.2.1 := congrArg (fun z : Ambient r d l => z.2.1) hye
    have h3 : y.2.2.1 = e.2.2 := congrArg (fun z : Ambient r d l => z.2.2) hye
    refine ⟨(y.1 + γ y.2.2.1, y.2), ?_, ?_⟩
    · change (y.1 + γ y.2.2.1 - γ y.2.2.1, y.2) ∈ M
      rw [add_sub_cancel_right]
      exact hy
    · refine Prod.ext ?_ (Prod.ext h2 h3)
      change y.1 + γ y.2.2.1 = e.1
      rw [h1, h3, sub_add_cancel]

/-- The moving translate of a family of bordisms along a smooth map `γ` to `ℝ^r` that is bounded
on the extended simplex: the member over `s` is translated by `γ s`. -/
def PBordSimplex.translateAlong (γ : (Fin (l + 1) → ℝ) → Fin r → ℝ) (hγ : ContDiff ℝ ∞ γ)
    (hb : ∃ C, ∀ s : ExtSimplex l, ‖γ s.1‖ ≤ C) (σ : PBordSimplex r n d k l) :
    PBordSimplex r n d k l where
  I := σ.I
  M := {x | (x.1 - γ x.2.2.1, x.2) ∈ σ.M}
  subset_box x hx := σ.subset_box (x.1 - γ x.2.2.1, x.2) hx
  isBounded := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    obtain ⟨C', hC'⟩ := hb
    refine isBounded_iff_forall_norm_le.2 ⟨C + C', ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 : ‖x.1 - γ x.2.2.1‖ ≤ C := hC _ ⟨_, hx, rfl⟩
    have h2 : ‖x.1‖ ≤ ‖x.1 - γ x.2.2.1‖ + ‖γ x.2.2.1‖ := by
      simpa using norm_add_le (x.1 - γ x.2.2.1) (γ x.2.2.1)
    linarith [hC' x.2.2]
  isClosed x hx hbox :=
    σ.isClosed _ ((Total.continuous_shear hγ.continuous).closure_preimage_subset σ.M hx) hbox
  proper K hK hKc := by
    refine isCompact_inter_preimage_of_isBounded ?_ (fun x hx hbox =>
      σ.isClosed _ ((Total.continuous_shear hγ.continuous).closure_preimage_subset σ.M hx) hbox)
      hK hKc
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    obtain ⟨C', hC'⟩ := hb
    refine isBounded_iff_forall_norm_le.2 ⟨C + C', ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 : ‖x.1 - γ x.2.2.1‖ ≤ C := hC _ ⟨_, hx, rfl⟩
    have h2 : ‖x.1‖ ≤ ‖x.1 - γ x.2.2.1‖ + ‖γ x.2.2.1‖ := by
      simpa using norm_add_le (x.1 - γ x.2.2.1) (γ x.2.2.1)
    linarith [hC' x.2.2]
  submersion x hx := by
    rw [Total.image_shear]
    refine IsSubmersiveOnAt.preimage_of_lift (Ambient.contDiff_shear hγ) (fun e => ?_)
      (fun e => congrArg Prod.snd (Ambient.snd_fderiv_shear hγ x.toAmbient e))
      (σ.submersion _ hx)
    obtain ⟨e', he', h2⟩ := Ambient.exists_fderiv_shear_eq (d := d) hγ x.toAmbient e
    exact ⟨e', he', congrArg Prod.snd h2⟩
  cut_submersive i j x hx h1 h2 := by
    rw [Total.image_shear]
    refine IsSubmersiveOnAt.preimage_of_lift (Ambient.contDiff_shear hγ) (fun e => ?_)
      (fun e => congrArg
        (fun v : (Fin d → ℝ) × (Fin (l + 1) → ℝ) =>
          ((fun j : {j : Fin d // i ≤ j} => v.1 j.1), v.2))
        (Ambient.snd_fderiv_shear hγ x.toAmbient e))
      (σ.cut_submersive i j _ hx h1 h2)
    obtain ⟨e', he', h2⟩ := Ambient.exists_fderiv_shear_eq (d := d) hγ x.toAmbient e
    refine ⟨e', he', ?_⟩
    change ((fun j => e'.2.1 j.1, e'.2.2) : ({j : Fin d // i ≤ j} → ℝ) × (Fin (l + 1) → ℝ)) =
      (fun j => e.2.1 j.1, e.2.2)
    rw [h2]

end Shear

end HigherBord

namespace HigherTangle

open HigherBord

section Moving

variable {r e n l m : ℕ} {k k' : Fin (e + n) → ℕ}

/-- The vector `(a, 0)` of `ℝ^r × ℝ^d` depends continuously on `a`. -/
theorem continuous_inlVec (d : ℕ) :
    Continuous (inlVec d : (Fin r → ℝ) → EuclideanSpace ℝ (Fin r ⊕ Fin d)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  rcases i with i | j
  · exact continuous_apply i
  · exact continuous_const

/-- The moving translate of a simplex of framed tangles along a smooth map `γ` to `ℝ^r` that is
bounded on the extended simplex: the member over `s` is translated by `γ s`, and the plane at a
point is the plane of the given framing at the point that is translated to it. -/
noncomputable def TangSimplex.translateAlong (γ : (Fin (l + 1) → ℝ) → Fin r → ℝ)
    (hγ : ContDiff ℝ ∞ γ) (hb : ∃ C, ∀ s : ExtSimplex l, ‖γ s.1‖ ≤ C)
    (σ : TangSimplex r e n k l) : TangSimplex r e n k l where
  toPBordSimplex := σ.toPBordSimplex.translateAlong γ hγ hb
  framing s := (σ.framing s).translate (-inlVec (e + n) (γ s.1)) (fibre_translate (γ s.1) σ.M s)
  continuous_framing := by
    have h1 : Continuous fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
        q.1 ∈ fibre (σ.toPBordSimplex.translateAlong γ hγ hb).M q.2} × unitInterval =>
        ((⟨(p.1.1.1 + -inlVec (e + n) (γ p.1.1.2.1), p.1.1.2),
          (fibre_translate (γ p.1.1.2.1) σ.M p.1.1.2).subset p.1.2⟩ :
          {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l // q.1 ∈ fibre σ.M q.2}),
          p.2) :=
      ((((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).add
        (((continuous_inlVec (e + n)).comp (hγ.continuous.comp (continuous_subtype_val.comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))))).neg)).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _).prodMk
            continuous_snd
    exact σ.continuous_framing.comp h1

namespace TangSimplex

/-- The fibres of a moving translate are the translates of the fibres. -/
theorem fibre_translateAlong (γ : (Fin (l + 1) → ℝ) → Fin r → ℝ) (hγ : ContDiff ℝ ∞ γ)
    (hb : ∃ C, ∀ s : ExtSimplex l, ‖γ s.1‖ ≤ C) (σ : TangSimplex r e n k l) (s : ExtSimplex l) :
    fibre (σ.translateAlong γ hγ hb).M s =
      (fun y => y + -inlVec (e + n) (γ s.1)) ⁻¹' fibre σ.M s :=
  fibre_translate (γ s.1) σ.M s

/-- Moving translates commute with the spatial structure maps: the pullback of a moving translate
is the moving translate of the pullback along the composite map. -/
theorem translateAlong_spatial (γ : (Fin (l + 1) → ℝ) → Fin r → ℝ) (hγ : ContDiff ℝ ∞ γ)
    (hb : ∃ C, ∀ s : ExtSimplex l, ‖γ s.1‖ ≤ C) (f : Fin (m + 1) → Fin (l + 1))
    (σ : TangSimplex r e n k l) :
    (σ.translateAlong γ hγ hb).spatial f =
      (σ.spatial f).translateAlong (fun x => γ (ExtSimplex.pushforward f x))
        (hγ.comp (ExtSimplex.pushforward f).contDiff)
        (hb.imp fun _ hC s => hC (ExtSimplex.map f s)) :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun _ _ _ _ _ => rfl

/-- A moving translate along a map that is constant on the extended simplex is a translate. -/
theorem translateAlong_of_forall_eq (γ : (Fin (l + 1) → ℝ) → Fin r → ℝ) (hγ : ContDiff ℝ ∞ γ)
    (hb : ∃ C, ∀ s : ExtSimplex l, ‖γ s.1‖ ≤ C) (a : Fin r → ℝ)
    (h : ∀ s : ExtSimplex l, γ s.1 = a) (σ : TangSimplex r e n k l) :
    σ.translateAlong γ hγ hb = σ.translate a := by
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl ?_) fun s v hv hv' t => ?_
  · ext x
    change (x.1 - γ x.2.2.1, x.2) ∈ σ.M ↔ (x.1 - a, x.2) ∈ σ.M
    rw [h]
  · have h0 : v + -inlVec (e + n) (γ s.1) = v + -inlVec (e + n) a := by rw [h]
    exact σ.framing_congr_point s h0 _ _ t

end TangSimplex

/-- The map `x ↦ φ(x i) • a` from `ℝ^(l+1)` to `ℝ^r`, for the smooth step function `φ` that
vanishes on `(-∞, 0]` and equals `1` on `[1, ∞)`. -/
noncomputable def stepPath (a : Fin r → ℝ) (i : Fin (l + 1)) (x : Fin (l + 1) → ℝ) : Fin r → ℝ :=
  Real.smoothTransition (x i) • a

/-- The step path is smooth. -/
theorem contDiff_stepPath (a : Fin r → ℝ) (i : Fin (l + 1)) : ContDiff ℝ ∞ (stepPath a i) :=
  (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ i)).smul contDiff_const

/-- The step path is bounded. -/
theorem norm_stepPath_le (a : Fin r → ℝ) (i : Fin (l + 1)) (x : Fin (l + 1) → ℝ) :
    ‖stepPath a i x‖ ≤ ‖a‖ := by
  rw [stepPath, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg a) (Real.smoothTransition.le_one _)

/-- The family that moves the members of a simplex of framed tangles along the step path: the
member over `s` is translated by `φ(s i) • a`. -/
noncomputable def TangSimplex.moving (a : Fin r → ℝ) (i : Fin (l + 1))
    (σ : TangSimplex r e n k l) : TangSimplex r e n k l :=
  σ.translateAlong (stepPath a i) (contDiff_stepPath a i) ⟨‖a‖, fun s => norm_stepPath_le a i s.1⟩

/-- A framed tangle is joined to each of its translates by an edge: the family over the extended
`1`-simplex that moves the tangle along the step path restricts to the tangle at the vertex `0`
and to its translate by `a` at the vertex `1`. -/
theorem TangSimplex.moving_spatial (a : Fin r → ℝ) (σ : TangSimplex r e n k 0) :
    ((σ.spatial fun _ => 0).moving a (1 : Fin 2)).spatial (fun _ => 0) = σ ∧
      ((σ.spatial fun _ => 0).moving a (1 : Fin 2)).spatial (fun _ => 1) = σ.translate a := by
  have hc : ∀ f : Fin 1 → Fin 2, ((σ.spatial fun _ => 0).spatial f) = σ := fun f => by
    rw [← TangSimplex.spatial_comp]
    have h : ((fun _ : Fin 2 => (0 : Fin 1)) ∘ f) = id := funext fun x => Subsingleton.elim _ _
    rw [h, TangSimplex.spatial_id]
  constructor
  · rw [TangSimplex.moving, TangSimplex.translateAlong_spatial,
      TangSimplex.translateAlong_of_forall_eq _ _ _ 0, TangSimplex.translate_zero, hc]
    intro s
    simp [stepPath, ExtSimplex.pushforward]
  · rw [TangSimplex.moving, TangSimplex.translateAlong_spatial,
      TangSimplex.translateAlong_of_forall_eq _ _ _ a, hc]
    intro s
    have hs : s.1 0 = 1 := by simpa [Fin.sum_univ_succ] using s.2
    simp [stepPath, ExtSimplex.pushforward, hs]

/-- Smooth simplices of configurations.  Let `γ j`, for `j < m`, be smooth maps from `ℝ^(l+1)` to
`ℝ^r` that are bounded on the extended simplex and have pairwise different values at each of its
points.  Then the configurations `{γ 0 s, …, γ (m - 1) s}` are the fibres of an `l`-simplex of
framed tangles of dimension zero in `ℝ^r`. -/
theorem TangSimplex.exists_fibre_eq_range {m : ℕ} (k : Fin (0 + 0) → ℕ)
    (γ : Fin m → (Fin (l + 1) → ℝ) → Fin r → ℝ) (hγ : ∀ j, ContDiff ℝ ∞ (γ j))
    (hb : ∀ j, ∃ C, ∀ s : ExtSimplex l, ‖γ j s.1‖ ≤ C)
    (hne : ∀ i j, i ≠ j → ∀ s : ExtSimplex l, γ i s.1 ≠ γ j s.1) :
    ∃ σ : TangSimplex r 0 0 k l, ∀ s : ExtSimplex l,
      fibre σ.M s = Set.range fun j => inlVec (0 + 0) (γ j s.1) := by
  obtain ⟨σ₀, hσ₀⟩ := (TangSimplex.exists_fibre_eq_iff_finite
    ({0} : Set (EuclideanSpace ℝ (Fin r ⊕ Fin (0 + 0)))) k l).2 (Set.finite_singleton 0)
  have hfib : ∀ j s, fibre (σ₀.translateAlong (γ j) (hγ j) (hb j)).M s =
      {inlVec (0 + 0) (γ j s.1)} := by
    intro j s
    rw [TangSimplex.fibre_translateAlong, hσ₀]
    ext v
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, add_neg_eq_zero]
  have hinj : ∀ a b : Fin r → ℝ, inlVec (0 + 0) a = inlVec (0 + 0) b → a = b := fun a b h =>
    funext fun i => congrArg (fun v : EuclideanSpace ℝ (Fin r ⊕ Fin (0 + 0)) => v (Sum.inl i)) h
  have hd : ∀ i j, i ≠ j → Disjoint (σ₀.translateAlong (γ i) (hγ i) (hb i)).M
      (σ₀.translateAlong (γ j) (hγ j) (hb j)).M := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 : (WithLp.toLp 2 (Sum.elim x.1 x.2.1) : EuclideanSpace ℝ (Fin r ⊕ Fin (0 + 0))) ∈
        fibre (σ₀.translateAlong (γ i) (hγ i) (hb i)).M x.2.2 := hx
    have h2 : (WithLp.toLp 2 (Sum.elim x.1 x.2.1) : EuclideanSpace ℝ (Fin r ⊕ Fin (0 + 0))) ∈
        fibre (σ₀.translateAlong (γ j) (hγ j) (hb j)).M x.2.2 := hx'
    rw [hfib, Set.mem_singleton_iff] at h1 h2
    exact hne i j hij x.2.2 (hinj _ _ (h1.symm.trans h2))
  obtain ⟨ρ, ⟨-, h2, -⟩, -⟩ := TangSimplex.existsUnique_iUnion σ₀.I
    (fun j => σ₀.translateAlong (γ j) (hγ j) (hb j)) (fun _ => rfl) hd
  refine ⟨ρ, fun s => Set.ext fun v => ?_⟩
  have h3 : v ∈ fibre ρ.M s ↔
      ∃ j, v ∈ fibre (σ₀.translateAlong (γ j) (hγ j) (hb j)).M s := by
    change (_ : Total r (0 + 0) l) ∈ ρ.M ↔ _
    rw [h2, Set.mem_iUnion]
    rfl
  rw [h3, Set.mem_range]
  refine exists_congr fun j => ?_
  rw [hfib, Set.mem_singleton_iff, eq_comm]

end Moving

end HigherTangle
