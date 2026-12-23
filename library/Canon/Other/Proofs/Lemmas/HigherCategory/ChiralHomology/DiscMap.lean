import Canon.Other.Proofs.HigherCategory.FactorizationHomology.DiscsAndOpens
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FramedMember

/-!
# Families of discs in the ambient space

A family over a simplex of smooth injective maps of the disc into `ℝ^∞ × ℝ^n`, each with a path of
invertible matrices from the identity. It lies in a framed member over a map of parameters when
its points do and the path ends at the derivative of the maps read in the framing of the member.
Rectilinear embeddings act on such families by precomposition, strictly.
-/

open CategoryTheory Opposite Set
open scoped ContDiff unitInterval

namespace Canon

variable {n l l' : ℕ} {a b : SimplexCategory}

/-- A family over the `l`-simplex of injective maps of the disc into the ambient space, smooth in
every finite projection, with a path of invertible matrices from the identity at each point. -/
@[ext]
structure DiscMap (n l : ℕ) where
  /-- The family of maps. -/
  toFun : Disc n → TopologicalSimplex l → Bordism.Ambient n
  /-- The paths of matrices, from the identity to the derivative read in a framing. -/
  homotopy : C((Disc n × TopologicalSimplex l) × I, Matrix (Fin n) (Fin n) ℝ)
  smooth : ∀ N, Bordism.IsSmoothAlongFibres
    (discExtend fun x s ↦ Bordism.projLinear n N (toFun x s)) (Metric.ball 0 1 ×ˢ univ)
  injective : ∀ s, Function.Injective fun x ↦ toFun x s
  det_ne_zero : ∀ q, (homotopy q).det ≠ 0
  homotopy_zero : ∀ p, homotopy (p, 0) = 1

namespace DiscMap

/-- The points of the family lie in the member over the parameters `base`, and the end of each
path expresses the derivative of the maps in the framing of the member. -/
def LiesIn (d : DiscMap n l) (T : FramedMember n a)
    (base : C(TopologicalSimplex l, TopologicalSimplex a.len)) : Prop :=
  ∃ h : ∀ x s, (d.toFun x s, base s) ∈ T.carrier, ∀ N (x : Disc n) (s : TopologicalSimplex l) e,
    Bordism.fibreDeriv (discExtend fun x s ↦ Bordism.projLinear n N (d.toFun x s)) (x.1, s)
        (EuclideanSpace.single e 1) =
      ∑ v, d.homotopy ((x, s), 1) v e •
        Bordism.projLinear n N (T.framing.vec ⟨_, h x s⟩ v)

theorem LiesIn.mem {d : DiscMap n l} {T : FramedMember n a}
    {base : C(TopologicalSimplex l, TopologicalSimplex a.len)} (h : d.LiesIn T base) (x : Disc n)
    (s : TopologicalSimplex l) : (d.toFun x s, base s) ∈ T.carrier :=
  h.1 x s

theorem LiesIn.postcomp {d : DiscMap n l} {T : FramedMember n a} {T' : FramedMember n b}
    {base : C(TopologicalSimplex l, TopologicalSimplex a.len)} (h : d.LiesIn T base)
    {f : a ⟶ b} (hf : T.IsOpenPart f T') : d.LiesIn T' ((TopologicalSimplex.map f).comp base) :=
  ⟨fun x s ↦ hf.mem (h.mem x s), fun N x s e ↦ by
    rw [h.2 N x s e, hf.vec_eq]
    rfl⟩

/-- The family pulled back along a continuous map of simplices. -/
noncomputable def comap (d : DiscMap n l)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) : DiscMap n l' where
  toFun x s := d.toFun x (u s)
  homotopy := d.homotopy.comp ⟨fun q ↦ ((q.1.1, u q.1.2), q.2), by fun_prop⟩
  smooth N := ((d.smooth N).pullback u.continuous).mono fun _ hq ↦ ⟨hq.1, mem_univ _⟩
  injective s := d.injective (u s)
  det_ne_zero q := d.det_ne_zero _
  homotopy_zero p := d.homotopy_zero _

theorem LiesIn.comap {d : DiscMap n l} {T : FramedMember n a}
    {base : C(TopologicalSimplex l, TopologicalSimplex a.len)} (h : d.LiesIn T base)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) : (d.comap u).LiesIn T (base.comp u) :=
  ⟨fun x s ↦ h.mem x (u s), fun N x s e ↦ h.2 N x (u s) e⟩

section Precomp

variable (d : DiscMap n l) (f : RectilinearFamily n (SegalGamma.mk 1) (SegalGamma.mk 1) l)
  (hf : f.IsActive)

/-- The path of matrices of a composite with a rectilinear embedding: that of the family, scaled
at time `t` by the power `t` of the radius. -/
noncomputable def precompHomotopy :
    C((Disc n × TopologicalSimplex l) × I, Matrix (Fin n) (Fin n) ℝ) where
  toFun q := f.radius (0 : Fin 1) q.1.2 ^ (q.2 : ℝ) •
    d.homotopy ((f.embed hf (0 : Fin 1) q.1.1 q.1.2, q.1.2), q.2)
  continuous_toFun := by
    refine ((((f.radius _).continuous.comp (continuous_snd.comp continuous_fst)).rpow
      (continuous_subtype_val.comp continuous_snd) fun q ↦ Or.inl (f.radius_pos _ _).ne')).smul
        (d.homotopy.continuous.comp ?_)
    refine ((Continuous.subtype_mk ?_ _).prodMk (continuous_snd.comp continuous_fst)).prodMk
      continuous_snd
    fun_prop

theorem smooth_precomp (N : ℕ) : Bordism.IsSmoothAlongFibres
    (discExtend fun x s ↦ Bordism.projLinear n N (d.toFun (f.embed hf (0 : Fin 1) x s) s))
    (Metric.ball 0 1 ×ˢ univ) := by
  have haff : Bordism.IsSmoothAlongFibres
      (fun q : EuclideanSpace ℝ (Fin n) × TopologicalSimplex l ↦
        f.centre (0 : Fin 1) q.2 + f.radius (0 : Fin 1) q.2 • q.1) (Metric.ball 0 1 ×ˢ univ) :=
    Bordism.IsSmoothAlongFibres.of_contDiff_param
      (g := fun p : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        p.2.1 + p.2.2 • p.1) (by fun_prop)
      (φ := fun s ↦ (f.centre (0 : Fin 1) s, f.radius (0 : Fin 1) s)) (by fun_prop) _
  have hball := Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1)
  refine ((d.smooth N).comp haff (hball.prod isOpen_univ) (hball.prod isOpen_univ)
    fun q hq ↦ ⟨(f.embed hf _ ⟨q.1, hq.1⟩ q.2).2, mem_univ _⟩).congr (hball.prod isOpen_univ)
      fun q hq ↦ ?_
  exact (discExtend_coe (fun x s ↦ Bordism.projLinear n N (d.toFun (f.embed hf (0 : Fin 1) x s) s))
    ⟨q.1, hq.1⟩ q.2).trans (discExtend_coe (fun x s ↦ Bordism.projLinear n N (d.toFun x s))
      (f.embed hf (0 : Fin 1) ⟨q.1, hq.1⟩ q.2) q.2).symm

theorem fibreDeriv_precomp (N : ℕ) (x : Disc n) (s : TopologicalSimplex l)
    (v : EuclideanSpace ℝ (Fin n)) :
    Bordism.fibreDeriv
        (discExtend fun x s ↦ Bordism.projLinear n N (d.toFun (f.embed hf (0 : Fin 1) x s) s))
        (x.1, s) v =
      f.radius (0 : Fin 1) s • Bordism.fibreDeriv
        (discExtend fun x s ↦ Bordism.projLinear n N (d.toFun x s))
        ((f.embed hf (0 : Fin 1) x s).1, s) v := by
  have h₁ : HasFDerivAt (fun e ↦ f.centre (0 : Fin 1) s + f.radius (0 : Fin 1) s • e)
      (f.radius (0 : Fin 1) s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x.1 :=
    ((hasFDerivAt_id x.1).const_smul (f.radius (0 : Fin 1) s)).const_add _
  have h₂ := (d.smooth N).hasFDerivAt
    (q := ((f.embed hf (0 : Fin 1) x s).1, s)) ⟨(f.embed hf _ x s).2, mem_univ _⟩
  have h₃ := h₂.comp x.1 h₁
  rw [Bordism.fibreDeriv, (h₃.congr_of_eventuallyEq (Filter.eventually_of_mem
    (Metric.isOpen_ball.mem_nhds x.2) fun e he ↦ ?_)).fderiv]
  · simp
  · exact (discExtend_coe
      (fun x s ↦ Bordism.projLinear n N (d.toFun (f.embed hf (0 : Fin 1) x s) s)) ⟨e, he⟩ s).trans
      (discExtend_coe (fun x s ↦ Bordism.projLinear n N (d.toFun x s))
        (f.embed hf (0 : Fin 1) ⟨e, he⟩ s) s).symm

/-- The composite of a rectilinear embedding of the disc with a family of discs. -/
noncomputable def precomp : DiscMap n l where
  toFun x s := d.toFun (f.embed hf (0 : Fin 1) x s) s
  homotopy := d.precompHomotopy f hf
  smooth := d.smooth_precomp f hf
  injective s x y h := by
    have he := congrArg Subtype.val (d.injective s h)
    exact Subtype.ext (smul_right_injective _ (f.radius_pos _ s).ne' (add_left_cancel he))
  det_ne_zero q := by
    simp only [precompHomotopy, ContinuousMap.coe_mk, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos (f.radius_pos _ _) _).ne')
      (d.det_ne_zero _)
  homotopy_zero p := by
    simp [precompHomotopy, d.homotopy_zero]

theorem LiesIn.precomp {d : DiscMap n l} {T : FramedMember n a}
    {base : C(TopologicalSimplex l, TopologicalSimplex a.len)} (h : d.LiesIn T base)
    (f : RectilinearFamily n (SegalGamma.mk 1) (SegalGamma.mk 1) l) (hf : f.IsActive) :
    (d.precomp f hf).LiesIn T base :=
  ⟨fun x s ↦ h.mem _ s, fun N x s e ↦ by
    show Bordism.fibreDeriv (discExtend fun x s ↦
      Bordism.projLinear n N (d.toFun (f.embed hf (0 : Fin 1) x s) s)) (x.1, s) _ = _
    rw [d.fibreDeriv_precomp, h.2]
    simp [DiscMap.precomp, precompHomotopy, Finset.smul_sum, smul_smul]⟩

theorem precomp_id :
    d.precomp (RectilinearFamily.id n (SegalGamma.mk 1) l)
      (RectilinearFamily.isActive_id _) = d := by
  have he : ∀ x s, (RectilinearFamily.id n (SegalGamma.mk 1) l).embed
      (RectilinearFamily.isActive_id _) (0 : Fin 1) x s = x := fun x s ↦
    Subtype.ext (by simp [RectilinearFamily.embed, RectilinearFamily.id])
  refine DiscMap.ext (funext fun x ↦ funext fun s ↦ ?_) (ContinuousMap.ext fun q ↦ ?_)
  · show d.toFun _ s = _
    rw [he]
  · show (1 : ℝ) ^ (q.2 : ℝ) • d.homotopy _ = _
    rw [Real.one_rpow, one_smul, he]

theorem precomp_precomp (g : RectilinearFamily n (SegalGamma.mk 1) (SegalGamma.mk 1) l)
    (hg : g.IsActive) :
    (d.precomp g hg).precomp f hf = d.precomp (f.comp g) (hf.comp hg) := by
  have ht : f.target hf (0 : Fin 1) = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine DiscMap.ext (funext fun x ↦ funext fun s ↦ ?_) (ContinuousMap.ext fun q ↦ ?_)
  · show d.toFun _ s = d.toFun _ s
    rw [RectilinearFamily.embed_comp hf hg, ht]
  · simp only [precomp, precompHomotopy, ContinuousMap.coe_mk]
    rw [RectilinearFamily.radius_comp hf hg, RectilinearFamily.embed_comp hf hg, ht, smul_smul,
      Real.mul_rpow (g.radius_pos _ _).le (f.radius_pos _ _).le, mul_comm]

end Precomp

end DiscMap

end Canon
