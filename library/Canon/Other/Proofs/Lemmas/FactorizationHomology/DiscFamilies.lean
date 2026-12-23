import Canon.Other.Proofs.Lemmas.FactorizationHomology.OpenSubsurface
import Canon.Other.Proofs.FactorizationHomology.StandardConfigurations
import Mathlib.Topology.CompactOpen

/-!
# Continuous families of disc embeddings

Families of positively embedded discs are continuous in a parameter when their points are. Discs
shrunk concentrically, a disc put beside a family which avoids it, and families moved into an open
subsurface containing them depend continuously on all the data.

## Main definitions

* `Canon.DiscConfiguration.shrink`: all discs shrunk concentrically.
* `Canon.DiscEmbeddings.beside`: a disc followed by a family avoiding it.
* `Canon.DiscEmbeddings.intoOpen`: families lying in an open subsurface, as families there.
-/

open Set Metric Topology Filter

noncomputable section

namespace Canon

universe u

variable {S : Type u} [TopologicalSpace S] {o : SurfaceOrientation S} {r : ℕ}
  {B : Type*} [TopologicalSpace B]

/-- All discs shrunk concentrically by the same factor. -/
def DiscConfiguration.shrink (r : ℕ) (ρ : ℝ) (hρ : ρ ∈ Ioc (0 : ℝ) 1) : DiscConfiguration r r where
  target := id
  centre := 0
  scale _ := ρ
  scale_ne_zero _ := Complex.ofReal_ne_zero.2 hρ.1.ne'
  inside _ := by
    rw [Pi.zero_apply, norm_zero, zero_add, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
    exact hρ.2
  separated _ _ h ht := absurd ht h

theorem DiscConfiguration.shrink_apply (e : DiscEmbeddings o r) (ρ : ℝ) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (i : Fin r) (z : PlaneDisc) :
    ((DiscConfiguration.shrink r ρ hρ).precomp e).1 (i, z) =
      discToPlane (fun w => e.1 (i, w)) (ρ * z) := by
  have h := (DiscConfiguration.shrink r ρ hρ).mem_ball i z
  simp only [DiscConfiguration.shrink, Pi.zero_apply, zero_add] at h
  rw [DiscConfiguration.precomp_apply, discToPlane, dif_pos h]
  exact congrArg e.1 (Prod.ext rfl (Subtype.ext (zero_add _)))

theorem DiscConfiguration.shrink_one (e : DiscEmbeddings o r) (h : (1 : ℝ) ∈ Ioc (0 : ℝ) 1) :
    (DiscConfiguration.shrink r 1 h).precomp e = e :=
  DiscEmbeddings.ext fun i z => by
    rw [DiscConfiguration.shrink_apply, Complex.ofReal_one, one_mul, discToPlane_coe]

namespace DiscEmbeddings

theorem continuous_eval_disc {f : B → DiscEmbeddings o r} (hf : Continuous f)
    {g : B → Fin r × PlaneDisc} (hg : Continuous g) : Continuous fun b => (f b).1 (g b) := by
  have : LocallyCompactSpace PlaneDisc := isOpen_ball.locallyCompactSpace
  exact (continuous_subtype_val.comp hf).eval hg

/-- Families of discs are continuous when all their points are. -/
theorem continuous_of_discs {f : B → DiscEmbeddings o r}
    (h : ∀ i, Continuous fun p : B × PlaneDisc => (f p.1).1 (i, p.2)) : Continuous f :=
  continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _
    ((continuous_prod_of_discrete_left (f := fun q : Fin r × (B × PlaneDisc) =>
      (f q.2.1).1 (q.1, q.2.2)) |>.2 h).comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)) :
          Continuous fun p : B × (Fin r × PlaneDisc) => (p.2.1, (p.1, p.2.2)))))

theorem continuous_precomp_shrink {f : B → DiscEmbeddings o r} (hf : Continuous f) {ρ : B → ℝ}
    (hρ : Continuous ρ) (h : ∀ b, ρ b ∈ Ioc (0 : ℝ) 1) :
    Continuous fun b => (DiscConfiguration.shrink r (ρ b) (h b)).precomp (f b) := by
  refine continuous_of_discs fun i => ?_
  refine continuous_eval_disc (hf.comp continuous_fst) (continuous_const.prodMk ?_)
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.add ((Complex.continuous_ofReal.comp (hρ.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd))

/-- A disc followed by a family of discs avoiding it. -/
def beside (a : DiscEmbeddings o 1) (e : DiscEmbeddings o r)
    (h : ∀ j z w, a.1 (0, z) ≠ e.1 (j, w)) : DiscEmbeddings o (r + 1) :=
  ⟨⟨fun q => Fin.cases (a.1 (0, q.2)) (fun j => e.1 (j, q.2)) q.1,
    continuous_prod_of_discrete_left.2 <| Fin.cases
      (a.1.continuous.comp (Continuous.prodMk_right 0))
      fun j => e.1.continuous.comp (Continuous.prodMk_right j)⟩, by
    have hincl : ∀ {n : ℕ} (i : Fin n),
        IsOpenEmbedding (Prod.mk i : PlaneDisc → Fin n × PlaneDisc) :=
      fun i => .of_continuous_injective_isOpenMap (Continuous.prodMk_right i)
        (fun _ _ h => congrArg Prod.snd h) fun U hU => by
          rw [← singleton_prod]
          exact (isOpen_discrete _).prod hU
    refine .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) ?_ ?_
    · rintro ⟨i, z⟩ ⟨j, w⟩ h'
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          have h'' := a.2.1.injective (a₁ := (0, z)) (a₂ := (0, w)) h'
          exact Prod.ext rfl (Prod.ext_iff.1 h'').2
        | succ j => exact absurd h' (h j z w)
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd h'.symm (h i w z)
        | succ j =>
          have h'' := e.2.1.injective (a₁ := (i, z)) (a₂ := (j, w)) h'
          exact Prod.ext (congrArg Fin.succ (Prod.ext_iff.1 h'').1) (Prod.ext_iff.1 h'').2
    · intro U hU
      rw [show U = ⋃ i, Prod.mk i '' (Prod.mk i ⁻¹' U) by ext ⟨i, z⟩; simp, image_iUnion]
      refine isOpen_iUnion fun i => ?_
      rw [← image_comp]
      induction i using Fin.cases with
      | zero => exact (a.2.1.comp (hincl 0)).isOpenMap _ (hU.preimage (Continuous.prodMk_right _))
      | succ i =>
        exact (e.2.1.comp (hincl i)).isOpenMap _ (hU.preimage (Continuous.prodMk_right _)),
    fun i z hz => Fin.cases (a.2.2 0 z hz) (fun j => e.2.2 j z hz) i⟩

theorem continuous_beside {a : B → DiscEmbeddings o 1} (ha : Continuous a)
    {e : B → DiscEmbeddings o r} (he : Continuous e)
    (h : ∀ b j z w, (a b).1 (0, z) ≠ (e b).1 (j, w)) :
    Continuous fun b => beside (a b) (e b) (h b) :=
  continuous_of_discs <| Fin.cases
    (continuous_eval_disc (ha.comp continuous_fst) (continuous_const.prodMk continuous_snd))
    fun _ => continuous_eval_disc (he.comp continuous_fst) (continuous_const.prodMk continuous_snd)

variable {U : Set S} (hU : IsOpen U)

/-- Families lying in an open subsurface, as families of discs of the subsurface. -/
def intoOpen (f : C(B, DiscEmbeddings o r)) (h : ∀ b p, (f b).1 p ∈ U) :
    C(B, DiscEmbeddings (o.restrict hU) r) where
  toFun b :=
    ⟨⟨fun p => ⟨(f b).1 p, h b p⟩, (f b).1.continuous.subtype_mk _⟩,
      IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal (f b).2.1, fun i z hz => by
        refine SurfaceOrientation.isPositiveAt_restrict (((f b).2.2 i z hz).congr ?_)
        filter_upwards [isOpen_ball.eventually_mem hz] with w hw
        simp [discToPlane, hw]⟩
  continuous_toFun := continuous_of_discs fun i => Continuous.subtype_mk
    (continuous_eval_disc (f.continuous.comp continuous_fst)
      (continuous_const.prodMk continuous_snd)) _

@[simp]
theorem includeOpen_intoOpen (f : C(B, DiscEmbeddings o r)) (h : ∀ b p, (f b).1 p ∈ U) (b : B) :
    includeOpen hU (intoOpen hU f h b) = f b :=
  DiscEmbeddings.ext fun _ _ => rfl

theorem includeOpen_mem (e : DiscEmbeddings (o.restrict hU) r) (p : Fin r × PlaneDisc) :
    (includeOpen hU e).1 p ∈ U :=
  (e.1 p).2

end DiscEmbeddings

end Canon

end
