import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FramedSubmanifold
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.LittleDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.UnitInterval

/-!
# Framed embeddings of discs

A framed embedding of a finite union of open discs into a framed manifold is an open embedding
together with a homotopy from the standard framing of the discs to the one pulled back from the
manifold. Rectilinear embeddings of discs act on them by precomposition, strictly.
-/

open CategoryTheory Opposite Set
open scoped ContDiff unitInterval

namespace Canon

variable {n : ℕ}

open scoped Classical in
/-- The extension by zero to all of `ℝⁿ` of a family of maps out of the disc. -/
noncomputable def discExtend {E : Type*} [Zero E] {P : Type*} (f : Disc n → P → E)
    (q : EuclideanSpace ℝ (Fin n) × P) : E :=
  if h : q.1 ∈ Metric.ball 0 1 then f ⟨q.1, h⟩ q.2 else 0

theorem discExtend_coe {E : Type*} [Zero E] {P : Type*} (f : Disc n → P → E) (x : Disc n) (p : P) :
    discExtend f (x.1, p) = f x p :=
  dif_pos x.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An `l`-simplex of the space of framed embeddings of `k` unit discs into a framed manifold
`M`: a family over the `l`-simplex, continuous in the `C^∞` topology, of injective maps of the
discs into `M`, and a homotopy from the standard framing to the one pulled back along the map,
recorded by the invertible matrices expressing the standard framing in the intermediate ones: at
its end the matrix is the derivative of the map in the framing of `M`. So the maps are open
embeddings.


-/
@[ext]
structure FramedEmbeddingFamily (M : FramedSubmanifold n E) (k l : ℕ) where
  /-- The family of maps. -/
  toFun : Fin k → Disc n → TopologicalSimplex l → M.carrier
  /-- The homotopy of framings. -/
  homotopy : C(((Fin k × Disc n) × TopologicalSimplex l) × I, Matrix (Fin n) (Fin n) ℝ)
  smooth : ∀ i, Bordism.IsSmoothAlongFibres (discExtend fun x s ↦ (toFun i x s : E))
    (Metric.ball 0 1 ×ˢ univ)
  injective : ∀ s, Function.Injective fun p : Fin k × Disc n ↦ toFun p.1 p.2 s
  det_ne_zero : ∀ q, (homotopy q).det ≠ 0
  homotopy_zero : ∀ p, homotopy (p, 0) = 1
  homotopy_one : ∀ i (x : Disc n) s a,
    Bordism.fibreDeriv (discExtend fun x s ↦ (toFun i x s : E)) (x.1, s)
        (EuclideanSpace.single a 1) =
      ∑ b, homotopy (((i, x), s), 1) b a • M.vec (toFun i x s) b

namespace RectilinearFamily

variable {X Y Z : SegalGamma} {l l' : ℕ}

/-- A family which sends no disc to the base point. -/
def IsActive (f : RectilinearFamily n X Y l) : Prop :=
  ∀ i, f.map.toFun i ≠ none

/-- The target disc of a disc, for an active family. -/
def target (f : RectilinearFamily n X Y l) (hf : f.IsActive) (i : Fin X.card) : Fin Y.card :=
  (f.map.toFun i).get (Option.isSome_iff_ne_none.2 (hf i))

theorem map_eq_target (f : RectilinearFamily n X Y l) (hf : f.IsActive) (i : Fin X.card) :
    f.map.toFun i = some (f.target hf i) :=
  (Option.some_get _).symm

theorem IsActive.comp {f : RectilinearFamily n X Y l} {g : RectilinearFamily n Y Z l}
    (hf : f.IsActive) (hg : g.IsActive) : (f.comp g).IsActive := fun i h ↦ by
  have h' : (f.map.toFun i).bind g.map.toFun = none := h
  rw [f.map_eq_target hf] at h'
  exact hg _ h'

theorem IsActive.comap {f : RectilinearFamily n X Y l} (hf : f.IsActive)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) : (f.comap u).IsActive :=
  hf

theorem isActive_id (X : SegalGamma) : (id n X l).IsActive := fun _ ↦ Option.some_ne_none _

theorem target_comp {f : RectilinearFamily n X Y l} {g : RectilinearFamily n Y Z l}
    (hf : f.IsActive) (hg : g.IsActive) (i : Fin X.card) :
    (f.comp g).target (hf.comp hg) i = g.target hg (f.target hf i) := by
  refine Option.some_injective _ ?_
  rw [← map_eq_target, ← map_eq_target]
  show (f.map.toFun i).bind g.map.toFun = _
  rw [f.map_eq_target hf]
  rfl

/-- The point of the target disc to which a point of a disc is sent. -/
def embed (f : RectilinearFamily n X Y l) (hf : f.IsActive) (i : Fin X.card) (x : Disc n)
    (s : TopologicalSimplex l) : Disc n :=
  ⟨f.centre i s + f.radius i s • x.1, mem_ball_zero_iff.2 (by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (f.radius_pos i s)]
    nlinarith [f.inside i s (hf i), f.radius_pos i s, mem_ball_zero_iff.1 x.2])⟩

theorem embed_injective (f : RectilinearFamily n X Y l) (hf : f.IsActive)
    (s : TopologicalSimplex l) :
    Function.Injective fun p : Fin X.card × Disc n ↦ (f.target hf p.1, f.embed hf p.1 p.2 s) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  simp only [Prod.mk.injEq] at h
  have he : f.centre i s + f.radius i s • x.1 = f.centre j s + f.radius j s • y.1 :=
    congrArg Subtype.val h.2
  by_cases hij : i = j
  · subst hij
    exact Prod.ext rfl (Subtype.ext
      (smul_right_injective _ (f.radius_pos i s).ne' (add_left_cancel he)))
  · exfalso
    have h' := f.separated i j s hij (hf i)
      (by rw [f.map_eq_target hf, f.map_eq_target hf, h.1])
    have h₁ : dist (f.centre i s) (f.centre i s + f.radius i s • x.1) < f.radius i s := by
      rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos (f.radius_pos i s)]
      nlinarith [f.radius_pos i s, mem_ball_zero_iff.1 x.2]
    have h₂ : dist (f.centre j s + f.radius j s • y.1) (f.centre j s) < f.radius j s := by
      rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos (f.radius_pos j s)]
      nlinarith [f.radius_pos j s, mem_ball_zero_iff.1 y.2]
    rw [← he] at h₂
    linarith [dist_triangle (f.centre i s) (f.centre i s + f.radius i s • x.1) (f.centre j s)]

theorem embed_comp {f : RectilinearFamily n X Y l} {g : RectilinearFamily n Y Z l}
    (hf : f.IsActive) (hg : g.IsActive) (i : Fin X.card) (x : Disc n)
    (s : TopologicalSimplex l) :
    (f.comp g).embed (hf.comp hg) i x s = g.embed hg (f.target hf i) (f.embed hf i x s) s := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (hg (f.target hf i))
  apply Subtype.ext
  simp [embed, comp, compCentre, compRadius, f.map_eq_target hf, hc, smul_add, smul_smul,
    add_assoc]

theorem radius_comp {f : RectilinearFamily n X Y l} {g : RectilinearFamily n Y Z l}
    (hf : f.IsActive) (hg : g.IsActive) (i : Fin X.card) (s : TopologicalSimplex l) :
    (f.comp g).radius i s = g.radius (f.target hf i) s * f.radius i s := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (hg (f.target hf i))
  simp [comp, compRadius, f.map_eq_target hf, hc]

end RectilinearFamily

namespace FramedEmbeddingFamily

variable {M : FramedSubmanifold n E} {X Y Z : SegalGamma} {k l l' : ℕ}

/-- The family pulled back along a continuous map of simplices. -/
noncomputable def comap (j : FramedEmbeddingFamily M k l)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) : FramedEmbeddingFamily M k l' where
  toFun i x s := j.toFun i x (u s)
  homotopy := j.homotopy.comp ⟨fun q ↦ ((q.1.1, u q.1.2), q.2), by fun_prop⟩
  smooth i := ((j.smooth i).pullback u.continuous).mono fun _ hq ↦ ⟨hq.1, mem_univ _⟩
  injective s := j.injective (u s)
  det_ne_zero q := j.det_ne_zero _
  homotopy_zero p := j.homotopy_zero _
  homotopy_one i x s a := j.homotopy_one i x (u s) a

/-- The homotopy of framings of a composite with rectilinear embeddings: that of the embedding,
scaled at time `t` by the power `t` of the radius. -/
noncomputable def precompHomotopy (j : FramedEmbeddingFamily M Y.card l)
    (f : RectilinearFamily n X Y l) (hf : f.IsActive) :
    C(((Fin X.card × Disc n) × TopologicalSimplex l) × I, Matrix (Fin n) (Fin n) ℝ) where
  toFun q := f.radius q.1.1.1 q.1.2 ^ (q.2 : ℝ) •
    j.homotopy (((f.target hf q.1.1.1, f.embed hf q.1.1.1 q.1.1.2 q.1.2), q.1.2), q.2)
  continuous_toFun := by
    have hc : ∀ i, Continuous fun q : (Disc n × TopologicalSimplex l) × I ↦
        f.radius i q.1.2 ^ (q.2 : ℝ) •
          j.homotopy (((f.target hf i, f.embed hf i q.1.1 q.1.2), q.1.2), q.2) := fun i ↦ by
      refine ((((f.radius i).continuous.comp (continuous_snd.comp continuous_fst)).rpow
        (continuous_subtype_val.comp continuous_snd) fun q ↦ Or.inl (f.radius_pos i _).ne')).smul
          (j.homotopy.continuous.comp ?_)
      refine ((continuous_const.prodMk (Continuous.subtype_mk ?_ _)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd
      fun_prop
    have hsrc : Continuous fun q : ((Fin X.card × Disc n) × TopologicalSimplex l) × I ↦
        (q.1.1.1, ((q.1.1.2, q.1.2), q.2)) := by fun_prop
    exact ((continuous_prod_of_discrete_left (f := fun p : Fin X.card ×
      ((Disc n × TopologicalSimplex l) × I) ↦ f.radius p.1 p.2.1.2 ^ (p.2.2 : ℝ) •
        j.homotopy (((f.target hf p.1, f.embed hf p.1 p.2.1.1 p.2.1.2), p.2.1.2), p.2.2))).2
      hc).comp hsrc

theorem smooth_precomp (j : FramedEmbeddingFamily M Y.card l)
    (f : RectilinearFamily n X Y l) (hf : f.IsActive) (i : Fin X.card) :
    Bordism.IsSmoothAlongFibres
      (discExtend fun x s ↦ (j.toFun (f.target hf i) (f.embed hf i x s) s : E))
      (Metric.ball 0 1 ×ˢ univ) := by
  have haff : Bordism.IsSmoothAlongFibres
      (fun q : EuclideanSpace ℝ (Fin n) × TopologicalSimplex l ↦
        f.centre i q.2 + f.radius i q.2 • q.1) (Metric.ball 0 1 ×ˢ univ) :=
    Bordism.IsSmoothAlongFibres.of_contDiff_param
      (g := fun p : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        p.2.1 + p.2.2 • p.1) (by fun_prop)
      (φ := fun s ↦ (f.centre i s, f.radius i s)) (by fun_prop) _
  have hmaps : MapsTo (fun q : EuclideanSpace ℝ (Fin n) × TopologicalSimplex l ↦
      (f.centre i q.2 + f.radius i q.2 • q.1, q.2)) (Metric.ball 0 1 ×ˢ univ)
      (Metric.ball 0 1 ×ˢ univ) :=
    fun q hq ↦ ⟨(f.embed hf i ⟨q.1, hq.1⟩ q.2).2, mem_univ _⟩
  refine ((j.smooth (f.target hf i)).comp haff (Metric.isOpen_ball.prod isOpen_univ)
    (Metric.isOpen_ball.prod isOpen_univ) hmaps).congr (Metric.isOpen_ball.prod isOpen_univ)
      fun q hq ↦ ?_
  have h₁ : q.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := hq.1
  have h₂ : f.centre i q.2 + f.radius i q.2 • q.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (hmaps hq).1
  simp only [discExtend, dif_pos h₁, dif_pos h₂, RectilinearFamily.embed]

theorem fibreDeriv_precomp (j : FramedEmbeddingFamily M Y.card l)
    (f : RectilinearFamily n X Y l) (hf : f.IsActive) (i : Fin X.card) (x : Disc n)
    (s : TopologicalSimplex l) (v : EuclideanSpace ℝ (Fin n)) :
    Bordism.fibreDeriv (discExtend fun x s ↦ (j.toFun (f.target hf i) (f.embed hf i x s) s : E))
        (x.1, s) v =
      f.radius i s • Bordism.fibreDeriv (discExtend fun x s ↦ (j.toFun (f.target hf i) x s : E))
        ((f.embed hf i x s).1, s) v := by
  have h₁ : HasFDerivAt (fun e ↦ f.centre i s + f.radius i s • e)
      (f.radius i s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x.1 :=
    ((hasFDerivAt_id x.1).const_smul (f.radius i s)).const_add _
  have h₂ := (j.smooth (f.target hf i)).hasFDerivAt
    (q := ((f.embed hf i x s).1, s)) ⟨(f.embed hf i x s).2, mem_univ _⟩
  have h₃ : (fun e ↦ discExtend (fun x s ↦ (j.toFun (f.target hf i) (f.embed hf i x s) s : E))
      (e, s)) =ᶠ[nhds x.1] fun e ↦ discExtend (fun x s ↦ (j.toFun (f.target hf i) x s : E))
        (f.centre i s + f.radius i s • e, s) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds x.2) fun e he ↦ by
      have he' : f.centre i s + f.radius i s • e ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        (f.embed hf i ⟨e, he⟩ s).2
      simp only [discExtend, dif_pos he, dif_pos he', RectilinearFamily.embed]
  rw [Bordism.fibreDeriv, ((h₂.comp x.1 h₁).congr_of_eventuallyEq h₃).fderiv]
  simp

/-- The composite of an active family of rectilinear embeddings with a family of framed
embeddings. -/
noncomputable def precomp (j : FramedEmbeddingFamily M Y.card l)
    (f : RectilinearFamily n X Y l) (hf : f.IsActive) : FramedEmbeddingFamily M X.card l where
  toFun i x s := j.toFun (f.target hf i) (f.embed hf i x s) s
  homotopy := j.precompHomotopy f hf
  smooth := j.smooth_precomp f hf
  injective s := (j.injective s).comp (f.embed_injective hf s)
  det_ne_zero q := by
    simp only [precompHomotopy, ContinuousMap.coe_mk, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos (f.radius_pos _ _) _).ne')
      (j.det_ne_zero _)
  homotopy_zero p := by
    simp [precompHomotopy, j.homotopy_zero]
  homotopy_one i x s a := by
    rw [fibreDeriv_precomp, j.homotopy_one]
    simp [precompHomotopy, Finset.smul_sum, smul_smul]

theorem precomp_id (j : FramedEmbeddingFamily M X.card l) :
    j.precomp (RectilinearFamily.id n X l) (RectilinearFamily.isActive_id X) = j := by
  have he : ∀ i x s, (RectilinearFamily.id n X l).embed (RectilinearFamily.isActive_id X) i x s
      = x := fun i x s ↦ Subtype.ext (by simp [RectilinearFamily.embed, RectilinearFamily.id])
  refine FramedEmbeddingFamily.ext (funext fun i ↦ funext fun x ↦ funext fun s ↦ ?_)
    (ContinuousMap.ext fun q ↦ ?_)
  · show j.toFun _ _ s = _
    rw [he]
    rfl
  · show (1 : ℝ) ^ (q.2 : ℝ) • j.homotopy _ = _
    rw [Real.one_rpow, one_smul, he]
    rfl

theorem precomp_precomp (j : FramedEmbeddingFamily M Z.card l)
    (g : RectilinearFamily n Y Z l) (hg : g.IsActive)
    (f : RectilinearFamily n X Y l) (hf : f.IsActive) :
    (j.precomp g hg).precomp f hf = j.precomp (f.comp g) (hf.comp hg) := by
  refine FramedEmbeddingFamily.ext (funext fun i ↦ funext fun x ↦ funext fun s ↦ ?_)
    (ContinuousMap.ext fun q ↦ ?_)
  · show j.toFun _ _ s = j.toFun _ _ s
    rw [RectilinearFamily.embed_comp hf hg, RectilinearFamily.target_comp hf hg]
  · simp only [precomp, precompHomotopy, ContinuousMap.coe_mk]
    rw [RectilinearFamily.radius_comp hf hg, RectilinearFamily.embed_comp hf hg,
      RectilinearFamily.target_comp hf hg, smul_smul,
      Real.mul_rpow (g.radius_pos _ _).le (f.radius_pos _ _).le, mul_comm]

theorem comap_precomp (j : FramedEmbeddingFamily M Y.card l)
    (f : RectilinearFamily n X Y l) (hf : f.IsActive)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (j.precomp f hf).comap u = (j.comap u).precomp (f.comap u) (hf.comap u) :=
  rfl

end FramedEmbeddingFamily

end Canon
