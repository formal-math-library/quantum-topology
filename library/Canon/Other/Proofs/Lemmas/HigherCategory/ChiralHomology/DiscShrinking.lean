import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscExtend
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscSpaceKan
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion

/-!
# Shrinking discs onto their centres

Precomposing a family of framed embeddings of discs with concentric shrinkings deforms it, keeping
the centres and shrinking the images, so the families landing in an open subset are weakly
equivalent to those with centres in it.

## Main results

* `Canon.FramedEmbeddingFamily.isWeakEquivalence_landing_centresIn`
-/

open CategoryTheory MonoidalCategory Opposite Set Simplicial

namespace Canon

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} {k l l' : ℕ}

namespace RectilinearFamily

/-- The concentric embeddings of `k` discs into themselves of a given radius. -/
def concentric (k : ℕ) (ρ : C(TopologicalSimplex l, ℝ)) (hρ : ∀ s, ρ s ∈ Ioc 0 1)
    (hn : n = 0 → ρ = ContinuousMap.const _ 1) :
    RectilinearFamily n (SegalGamma.mk k) (SegalGamma.mk k) l where
  map := 𝟙 _
  centre _ := ContinuousMap.const _ 0
  radius _ := ρ
  radius_pos _ s := (hρ s).1
  inside _ s _ := by simpa using (hρ s).2
  separated i j _ hij _ h := absurd (Option.some_injective _ h) hij
  centre_of_none _ h := (Option.some_ne_none _ h).elim
  radius_of_none _ h := (Option.some_ne_none _ h).elim
  radius_of_dim_zero h _ := hn h

theorem isActive_concentric (k : ℕ) (ρ : C(TopologicalSimplex l, ℝ)) (hρ : ∀ s, ρ s ∈ Ioc 0 1)
    (hn : n = 0 → ρ = ContinuousMap.const _ 1) : (concentric (n := n) k ρ hρ hn).IsActive :=
  fun _ ↦ Option.some_ne_none _

end RectilinearFamily

namespace FramedEmbeddingFamily

/-- The discs of a family with centres in an open subset land in it once small enough. -/
theorem exists_radius {V : Set M.carrier} (hV : IsOpen V) (j : FramedEmbeddingFamily M k l)
    (hj : ∀ i s, j.toFun i (centre n) s ∈ V) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ (n = 0 → c = 1) ∧
      ∀ i s (x : Disc n), ‖(x : EuclideanSpace ℝ (Fin n))‖ < c → j.toFun i x s ∈ V := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, le_rfl, fun _ ↦ rfl, fun i s x _ ↦
      (Subtype.ext (Subsingleton.elim _ _) : centre 0 = x) ▸ hj i s⟩
  have h : ∀ i, ∀ᶠ x : Disc n in nhds (centre n), ∀ s ∈ univ, j.toFun i x s ∈ V := fun i ↦
    isCompact_univ.eventually_forall_of_forall_eventually fun s _ ↦
      (j.continuous_toFun i).continuousAt.eventually (hV.mem_nhds (hj i s))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 h)
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun h0 ↦ absurd h0 hn.ne',
    fun i s x hx ↦ hball ?_ i s (mem_univ s)⟩
  exact (dist_zero_right (x : EuclideanSpace ℝ (Fin n))).trans_lt (hx.trans_le (min_le_left _ _))

variable (M k) (c : ℝ)

/-- The radius at time `e` of the shrinking to radius `c`. -/
noncomputable def shrinkRadius {L : SimplexCategory} (e : L ⟶ ⦋1⦌) :
    C(TopologicalSimplex L.len, ℝ) :=
  ⟨fun s ↦ 1 - (1 - c) * (TopologicalSimplex.map e s).1 (1 : Fin 2),
    continuous_const.sub (continuous_const.mul ((continuous_apply _).comp
      (continuous_subtype_val.comp (TopologicalSimplex.map e).continuous)))⟩

/-- The radius along a constant simplex of the interval: `1` at the start and `c` at the end. -/
theorem shrinkRadius_const (L : SimplexCategory) (i : Fin 2) :
    shrinkRadius c (SimplexCategory.const L ⦋1⦌ i) =
      ContinuousMap.const _ (if i = 0 then 1 else c) := by
  refine ContinuousMap.ext fun s ↦ ?_
  show 1 - (1 - c) * FunOnFinite.linearMap ℝ ℝ (fun _ ↦ i) s.1 (1 : Fin 2) = _
  rw [FunOnFinite.linearMap_apply_apply]
  fin_cases i <;> simp [s.2.2]

variable {c} (hc : c ∈ Ioc (0 : ℝ) 1)
include hc

theorem shrinkRadius_mem {L : SimplexCategory} (e : L ⟶ ⦋1⦌) (s : TopologicalSimplex L.len) :
    shrinkRadius c e s ∈ Ioc 0 1 := by
  have h₀ := (TopologicalSimplex.map e s).2.1 (1 : Fin 2)
  have h₁ : (TopologicalSimplex.map e s).1 (1 : Fin 2) ≤ 1 :=
    stdSimplex.le_one (TopologicalSimplex.map e s) (1 : Fin 2)
  constructor <;> simp only [shrinkRadius, ContinuousMap.coe_mk] <;>
    nlinarith [hc.1, hc.2, h₀, h₁]

variable (hn : n = 0 → c = 1)
include hn

omit hc in
theorem shrinkRadius_of_dim_zero {L : SimplexCategory} (e : L ⟶ ⦋1⦌) (h : n = 0) :
    shrinkRadius c e = ContinuousMap.const _ 1 :=
  ContinuousMap.ext fun s ↦ by simp [shrinkRadius, hn h]

/-- The family shrunk concentrically along a simplex of the interval. -/
noncomputable def shrink {L : SimplexCategory} (e : L ⟶ ⦋1⦌)
    (j : FramedEmbeddingFamily M k L.len) : FramedEmbeddingFamily M k L.len :=
  j.precomp (X := SegalGamma.mk k) (Y := SegalGamma.mk k)
    (RectilinearFamily.concentric k (shrinkRadius c e) (shrinkRadius_mem hc e)
      (shrinkRadius_of_dim_zero hn e))
    (RectilinearFamily.isActive_concentric _ _ _ _)

theorem shrink_toFun {L : SimplexCategory} (e : L ⟶ ⦋1⦌) (j : FramedEmbeddingFamily M k L.len)
    (i : Fin k) (x : Disc n) (s : TopologicalSimplex L.len) :
    ∃ y : Disc n, (y : EuclideanSpace ℝ (Fin n)) = shrinkRadius c e s • x.1 ∧
      (shrink M k hc hn e j).toFun i x s = j.toFun i y s :=
  ⟨_, zero_add _, rfl⟩

/-- The deformation of families with centres in a subset shrinking their discs to radius `c`. -/
noncomputable def shrinking (V : Set M.carrier) :
    (centresIn M k V : SSet.{0}) ⊗ Δ[1] ⟶ (centresIn M k V : SSet.{0}) where
  app L := ↾fun p ↦ ⟨shrink M k hc hn (SSet.stdSimplex.objEquiv p.2) p.1.1, fun i s ↦ by
    obtain ⟨y, hy, h⟩ :=
      shrink_toFun M k hc hn (SSet.stdSimplex.objEquiv p.2) p.1.1 i (centre n) s
    rw [h, show y = centre n from Subtype.ext (hy.trans (smul_zero _))]
    exact p.1.2 i s⟩
  naturality L L' u := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (by
    have he : shrinkRadius c (u.unop ≫ SSet.stdSimplex.objEquiv p.2) =
        (shrinkRadius c (SSet.stdSimplex.objEquiv p.2)).comp (TopologicalSimplex.map u.unop) :=
      ContinuousMap.ext fun s ↦ by simp [shrinkRadius]
    show shrink M k hc hn (u.unop ≫ SSet.stdSimplex.objEquiv p.2)
        (p.1.1.comap (TopologicalSimplex.map u.unop)) =
      (shrink M k hc hn (SSet.stdSimplex.objEquiv p.2) p.1.1).comap _
    unfold shrink
    refine Eq.trans ?_ (comap_precomp (X := SegalGamma.mk k) (Y := SegalGamma.mk k) _ _ _ _).symm
    congr 1
    exact RectilinearFamily.ext rfl rfl (funext fun _ ↦ he))

theorem ι₀_shrinking (V : Set M.carrier) : SSet.ι₀ ≫ shrinking M k hc hn V = 𝟙 _ := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
  have he : shrinkRadius c (SSet.stdSimplex.objEquiv
      ((SSet.ι₀ (X := (centresIn M k V : SSet.{0}))).app L z).2) = ContinuousMap.const _ 1 :=
    shrinkRadius_const c L.unop 0
  show shrink M k hc hn _ z.1 = z.1
  refine Eq.trans ?_ (z.1.precomp_id (X := SegalGamma.mk k))
  unfold shrink
  congr 1
  exact RectilinearFamily.ext rfl rfl (funext fun _ ↦ he)

omit hn hc in
/-- The families landing in an open subset are weakly equivalent to those with centres in it. -/
theorem isWeakEquivalence_landing_centresIn {V : Set M.carrier} (hV : IsOpen V) :
    IsWeakEquivalence (Subfunctor.homOfLe (landing_le_centresIn (M := M) (k := k) (V := V))) := by
  refine isWeakEquivalence_homOfLe_of_deformations _ fun l t ↦ ?_
  obtain ⟨c, hc₀, hc₁, hn, hc⟩ := exists_radius hV t.1 t.2
  refine ⟨shrinking M k ⟨hc₀, hc₁⟩ hn V, ι₀_shrinking M k _ hn V, fun L z hz i x s ↦ ?_, ?_⟩
  · obtain ⟨y, -, h⟩ := shrink_toFun M k ⟨hc₀, hc₁⟩ hn (SSet.stdSimplex.objEquiv z.2) z.1.1 i x s
    exact h ▸ hz i y s
  · intro i x s
    obtain ⟨y, hy, h⟩ := shrink_toFun M k ⟨hc₀, hc₁⟩ hn
      (SSet.stdSimplex.objEquiv ((SSet.ι₁ (X := (centresIn M k V : SSet.{0}))).app (op ⦋l⦌) t).2)
      t.1 i x s
    refine (h ▸ hc i s y ?_ :)
    have he : shrinkRadius c (SSet.stdSimplex.objEquiv
        ((SSet.ι₁ (X := (centresIn M k V : SSet.{0}))).app (op ⦋l⦌) t).2) s = c := by
      exact congrArg (fun f : C(_, ℝ) ↦ f s) (shrinkRadius_const c ⦋l⦌ 1)
    rw [hy, he, norm_smul, Real.norm_eq_abs, abs_of_pos hc₀]
    exact mul_lt_of_lt_one_right hc₀ (mem_ball_zero_iff.1 x.2)

end FramedEmbeddingFamily

end Canon
