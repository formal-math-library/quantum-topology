/-
Towers of singular chains over a homeomorphism of finite order.
-/
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.Homology.CyclicTower
import Canon.Lemmas.SingularHomology.PairAdditivity

/-!
# Towers of singular chains over a homeomorphism of finite order

Let `T` be a homeomorphism of a space `X` with `T ^ p = 1`.  It acts on the integral singular
chains of `X`; write `N = 1 + T + ⋯ + T ^ (p - 1)`.  A tower of chains (see
`CyclicTower.IsTower`) over the chain of a point `x` consists of chains `e₁`, `e₂`, `e₃` with
`∂ e₁ = T x - x`, `∂ e₂ = N e₁`, `∂ e₃ = T e₂ - e₂`; then `N e₃` is a cycle.

If `X` is path-connected with vanishing first and second homology, and the powers of `T` act
trivially on the third homology, towers exist over every point, and the class of `N e₃` in
`H₃(X)` modulo `p` does not depend on the tower: it is an invariant of the action, natural for
equivariant maps, and it is multiplied by `k ^ 2` when `T` is replaced by `T ^ k`.

## Main definitions and results

* `AlgebraicTopology.chainD`, `AlgebraicTopology.chainPush`, `AlgebraicTopology.chainAct`: the
  differential of the integral singular chains, the map induced by a continuous map, and the
  action of the homeomorphisms, as additive maps.
* `AlgebraicTopology.exists_isTower`: towers exist.
* `AlgebraicTopology.isCycle_norm`: `N e₃` is a cycle.
* `AlgebraicTopology.exists_cycleClass_norm_eq`: two towers have classes that differ by a
  multiple of `p`.
* `AlgebraicTopology.isTower_chainPush`: towers are carried along equivariant maps.
* `AlgebraicTopology.IsTowerClass T p a`: the class `a` of the third homology is the class of
  the cycle `N e₃` of a tower over a point; `AlgebraicTopology.exists_isTowerClass`,
  `AlgebraicTopology.IsTowerClass.exists_eq_add_nsmul`, `AlgebraicTopology.IsTowerClass.map`,
  `AlgebraicTopology.IsTowerClass.pow`: existence, uniqueness modulo `p`, naturality, and the
  factor `k ^ 2` for the power `T ^ k`.
-/

open CategoryTheory AlgebraicTopology

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The differential of the integral singular chain complex of a space, as an additive map. -/
def chainD (X : Type) [TopologicalSpace X] (n : ℕ) :
    (singularChainComplexB ℤ X).X (n + 1) →+ (singularChainComplexB ℤ X).X n :=
  ((singularChainComplexB ℤ X).d (n + 1) n).hom.toAddMonoidHom

/-- The map induced on integral singular chains by a continuous map, as an additive map. -/
def chainPush (f : C(X, Y)) (n : ℕ) :
    (singularChainComplexB ℤ X).X n →+ (singularChainComplexB ℤ Y).X n :=
  ((singularChainMap ℤ f).f n).hom.toAddMonoidHom

/-- The differential of singular chains squares to zero. -/
theorem chainD_chainD (n : ℕ) (x : (singularChainComplexB ℤ X).X (n + 2)) :
    chainD X n (chainD X (n + 1) x) = 0 :=
  congrArg (fun g => g.hom x) ((singularChainComplexB ℤ X).d_comp_d (n + 2) (n + 1) n)

/-- The map induced by a continuous map commutes with the differential. -/
theorem chainPush_chainD (f : C(X, Y)) (n : ℕ) (x : (singularChainComplexB ℤ X).X (n + 1)) :
    chainPush f n (chainD X n x) = chainD Y n (chainPush f (n + 1) x) :=
  (congrArg (fun g => g.hom x) ((singularChainMap ℤ f).comm (n + 1) n)).symm

/-- The map induced on chains by a composition is the composition of the induced maps. -/
theorem chainPush_comp {Z : Type} [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ)
    (x : (singularChainComplexB ℤ X).X n) :
    chainPush (g.comp f) n x = chainPush g n (chainPush f n x) :=
  congrArg (fun k => (k.f n).hom x) (singularChainMap_comp ℤ f g)

/-- The map induced on chains by the identity is the identity. -/
theorem chainPush_id (n : ℕ) (x : (singularChainComplexB ℤ X).X n) :
    chainPush (ContinuousMap.id X) n x = x := by
  have h : singularChainMap ℤ (ContinuousMap.id X) = 𝟙 _ :=
    ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map_id
      (TopCat.of X)
  exact congrArg (fun k => (k.f n).hom x) h

/-- The map induced on chains sends the chain of a point to the chain of its image. -/
theorem chainPush_point (f : C(X, Y)) (x : X) :
    chainPush f 0 (singularChainComplexB.ofSimplex ℤ 0 (ContinuousMap.const _ x)) =
      singularChainComplexB.ofSimplex ℤ 0 (ContinuousMap.const _ (f x)) :=
  singularChainComplexB.map_ofSimplex ℤ f (ContinuousMap.const _ x)

/-- The action of the homeomorphisms of a space on its integral singular chains. -/
def chainAct (X : Type) [TopologicalSpace X] (n : ℕ) :
    (X ≃ₜ X) →* AddMonoid.End ((singularChainComplexB ℤ X).X n) where
  toFun T := chainPush (T : C(X, X)) n
  map_one' := by
    ext x
    exact chainPush_id n x
  map_mul' T T' := by
    ext x
    exact chainPush_comp (T' : C(X, X)) (T : C(X, X)) n x

/-- The action of a homeomorphism on chains commutes with the differential. -/
theorem chainD_chainAct (T : X ≃ₜ X) (n : ℕ) (x : (singularChainComplexB ℤ X).X (n + 1)) :
    chainD X n (chainAct X (n + 1) T x) = chainAct X n T (chainD X n x) :=
  (chainPush_chainD (T : C(X, X)) n x).symm

/-- The action on chains of a homeomorphism with `T ^ p = 1` has `p`-th power one. -/
theorem chainAct_pow_eq_one {T : X ≃ₜ X} {p : ℕ} (hT : T ^ p = 1) (n : ℕ) :
    chainAct X n T ^ p = 1 := by
  rw [← map_pow, hT, map_one]

/-- A cycle of positive degree of the singular chains of a space whose homology vanishes in that
degree is a boundary. -/
theorem exists_chainD_eq (n : ℕ)
    (h : Subsingleton ((singularChainComplexB ℤ X).homology (n + 1)))
    (c : (singularChainComplexB ℤ X).X (n + 1)) (hc : chainD X n c = 0) :
    ∃ x, chainD X (n + 1) x = c :=
  (cycleClass_eq_zero_iff ℤ (n + 1) c ((isCycle_succ_iff ℤ n c).2 hc)).1 (Subsingleton.elim _ _)

/-- In a path-connected space the difference of the chains of two points is a boundary. -/
theorem exists_chainD_eq_point_sub [PathConnectedSpace X] (x y : X) :
    ∃ e : (singularChainComplexB ℤ X).X 1, chainD X 0 e =
      singularChainComplexB.ofSimplex ℤ 0 (ContinuousMap.const _ y) -
        singularChainComplexB.ofSimplex ℤ 0 (ContinuousMap.const _ x) := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined x y
  let s : C(stdSimplex ℝ (Fin 2), X) := γ.toContinuousMap.comp
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
  have h0 : s.comp (stdFace 0) = ContinuousMap.const _ y := by
    ext t
    rw [ContinuousMap.comp_apply, stdFace_zero_apply]
    exact (congrArg γ stdSimplexHomeomorphUnitInterval_one).trans γ.target
  have h1 : s.comp (stdFace 1) = ContinuousMap.const _ x := by
    ext t
    rw [ContinuousMap.comp_apply, stdFace_zero_apply]
    exact (congrArg γ stdSimplexHomeomorphUnitInterval_zero).trans γ.source
  refine ⟨singularChainComplexB.ofSimplex ℤ 1 s, ?_⟩
  refine (singularChainComplexB.d_ofSimplex ℤ s).trans ?_
  rw [Fin.sum_univ_two, h0, h1]
  simp [sub_eq_add_neg]

section Tower

variable {T : X ≃ₜ X} {p : ℕ}

/-- The chain `N e₃` of a tower is a cycle. -/
theorem isCycle_norm (hT : T ^ p = 1)
    {e₀ : (singularChainComplexB ℤ X).X 0} {e₁ : (singularChainComplexB ℤ X).X 1}
    {e₂ : (singularChainComplexB ℤ X).X 2} {e₃ : (singularChainComplexB ℤ X).X 3}
    (h : CyclicTower.IsTower (chainD X) (fun n => chainAct X n T) p e₀ e₁ e₂ e₃) :
    IsCycle ℤ (singularChainComplexB ℤ X) 3
      (CyclicTower.norm (fun n => chainAct X n T) p 3 e₃) := by
  rw [isCycle_succ_iff]
  refine (CyclicTower.d_norm (d := chainD X) (t := fun n => chainAct X n T) (p := p)
    (fun n x => chainD_chainAct T n x) 2 e₃).trans ?_
  rw [h.d_three]
  exact CyclicTower.norm_sub (t := fun n => chainAct X n T)
    (fun n => chainAct_pow_eq_one hT n) 2 e₂

/-- **Towers exist.**  In a path-connected space with vanishing first and second homology there
is a tower over the chain of every point, for every homeomorphism `T` with `T ^ p = 1`. -/
theorem exists_isTower [PathConnectedSpace X] (hT : T ^ p = 1)
    (h1 : Subsingleton ((singularChainComplexB ℤ X).homology 1))
    (h2 : Subsingleton ((singularChainComplexB ℤ X).homology 2)) (x : X) :
    ∃ e₁ e₂ e₃, CyclicTower.IsTower (chainD X) (fun n => chainAct X n T) p
      (singularChainComplexB.ofSimplex ℤ 0 (ContinuousMap.const _ x)) e₁ e₂ e₃ := by
  have hdt := fun n x => chainD_chainAct T n x
  have htp := fun n => chainAct_pow_eq_one hT n
  obtain ⟨e₁, he₁⟩ := exists_chainD_eq_point_sub x (T x)
  have he₁' : chainD X 0 e₁ = chainAct X 0 T
      (singularChainComplexB.ofSimplex ℤ 0 (ContinuousMap.const _ x)) -
        singularChainComplexB.ofSimplex ℤ 0 (ContinuousMap.const _ x) := by
    refine he₁.trans ?_
    congr 1
    exact (chainPush_point (T : C(X, X)) x).symm
  obtain ⟨e₂, he₂⟩ := exists_chainD_eq 0 h1
    (CyclicTower.norm (fun n => chainAct X n T) p 1 e₁) (by
      refine (CyclicTower.d_norm (d := chainD X) (t := fun n => chainAct X n T) (p := p)
        hdt 0 e₁).trans ?_
      rw [he₁']
      exact CyclicTower.norm_sub (t := fun n => chainAct X n T) htp 0 _)
  obtain ⟨e₃, he₃⟩ := exists_chainD_eq 1 h2 (chainAct X 2 T e₂ - e₂) (by
    rw [map_sub, hdt, he₂,
      CyclicTower.apply_norm (t := fun n => chainAct X n T) htp 1 e₁, sub_self])
  exact ⟨e₁, e₂, e₃, he₁', he₂, he₃⟩

/-- If the powers of `T` act trivially on the third homology, the class of `N z` is `p` times the
class of `z`, for every cycle `z` of degree three. -/
theorem cycleClass_norm
    (hT3 : ∀ (i : ℕ) (a : (singularChainComplexB ℤ X).homology 3),
      (HomologicalComplex.homologyMap (singularChainMap ℤ ((T ^ i : X ≃ₜ X) : C(X, X))) 3).hom a
        = a)
    {z : (singularChainComplexB ℤ X).X 3} (hz : IsCycle ℤ (singularChainComplexB ℤ X) 3 z) :
    IsCycle ℤ (singularChainComplexB ℤ X) 3 (CyclicTower.norm (fun n => chainAct X n T) p 3 z) ∧
      cycleClass ℤ (singularChainComplexB ℤ X) 3
        (CyclicTower.norm (fun n => chainAct X n T) p 3 z) =
          p • cycleClass ℤ (singularChainComplexB ℤ X) 3 z := by
  have hpow : ∀ i : ℕ, (chainAct X 3 T ^ i) z = chainPush ((T ^ i : X ≃ₜ X) : C(X, X)) 3 z := by
    intro i
    rw [← map_pow]
    rfl
  have hzi : ∀ i : ℕ, IsCycle ℤ (singularChainComplexB ℤ X) 3 ((chainAct X 3 T ^ i) z) := by
    intro i
    rw [hpow]
    exact isCycle_map ℤ _ 3 z hz
  constructor
  · rw [CyclicTower.norm, CyclicTower.sum_apply]
    exact IsCycle.sum ℤ 3 _ _ fun i _ => hzi i
  · rw [CyclicTower.norm, CyclicTower.sum_apply, cycleClass_sum ℤ 3 _ _ fun i _ => hzi i]
    rw [Finset.sum_congr rfl fun i _ => ?_, Finset.sum_const, Finset.card_range]
    rw [hpow]
    exact (homologyMap_cycleClass ℤ (singularChainMap ℤ ((T ^ i : X ≃ₜ X) : C(X, X))) 3 z
      hz).symm.trans (hT3 i _)

/-- **The class of a tower is well defined modulo `p`.**  In a path-connected space with
vanishing first and second homology, for a homeomorphism `T` with `T ^ p = 1` whose powers act
trivially on the third homology, the classes of the cycles `N e₃` of two towers over points
differ by a multiple of `p`. -/
theorem exists_cycleClass_norm_eq [PathConnectedSpace X] (hT : T ^ p = 1)
    (h1 : Subsingleton ((singularChainComplexB ℤ X).homology 1))
    (h2 : Subsingleton ((singularChainComplexB ℤ X).homology 2))
    (hT3 : ∀ (i : ℕ) (a : (singularChainComplexB ℤ X).homology 3),
      (HomologicalComplex.homologyMap (singularChainMap ℤ ((T ^ i : X ≃ₜ X) : C(X, X))) 3).hom a
        = a)
    {x x' : X} {e₁ e₁' : (singularChainComplexB ℤ X).X 1}
    {e₂ e₂' : (singularChainComplexB ℤ X).X 2} {e₃ e₃' : (singularChainComplexB ℤ X).X 3}
    (h : CyclicTower.IsTower (chainD X) (fun n => chainAct X n T) p
      (singularChainComplexB.ofSimplex ℤ 0 (ContinuousMap.const _ x)) e₁ e₂ e₃)
    (h' : CyclicTower.IsTower (chainD X) (fun n => chainAct X n T) p
      (singularChainComplexB.ofSimplex ℤ 0 (ContinuousMap.const _ x')) e₁' e₂' e₃') :
    ∃ a : (singularChainComplexB ℤ X).homology 3,
      cycleClass ℤ (singularChainComplexB ℤ X) 3
          (CyclicTower.norm (fun n => chainAct X n T) p 3 e₃') =
        cycleClass ℤ (singularChainComplexB ℤ X) 3
          (CyclicTower.norm (fun n => chainAct X n T) p 3 e₃) + p • a := by
  have hdt := fun n x => chainD_chainAct T n x
  have htp := fun n => chainAct_pow_eq_one hT n
  obtain ⟨z, hz, hN⟩ := h.exists_norm_sub_eq hdt htp h'
    (exists_chainD_eq_point_sub x x')
    (exists_chainD_eq 0 h1) (exists_chainD_eq 1 h2)
  have hzc : IsCycle ℤ (singularChainComplexB ℤ X) 3 z := (isCycle_succ_iff ℤ 2 z).2 hz
  refine ⟨cycleClass ℤ (singularChainComplexB ℤ X) 3 z, ?_⟩
  have hsum : CyclicTower.norm (fun n => chainAct X n T) p 3 e₃' =
      CyclicTower.norm (fun n => chainAct X n T) p 3 e₃ +
        CyclicTower.norm (fun n => chainAct X n T) p 3 z := by
    rw [← hN]
    abel
  rw [hsum, cycleClass_add ℤ 3 _ _ (isCycle_norm hT h) (cycleClass_norm hT3 hzc).1,
    (cycleClass_norm hT3 hzc).2]

/-- **Towers are natural.**  A continuous map that intertwines two homeomorphisms carries the
towers of the first to towers of the second. -/
theorem isTower_chainPush {T' : Y ≃ₜ Y} (f : C(X, Y)) (hf : ∀ x, f (T x) = T' (f x))
    {e₀ : (singularChainComplexB ℤ X).X 0} {e₁ : (singularChainComplexB ℤ X).X 1}
    {e₂ : (singularChainComplexB ℤ X).X 2} {e₃ : (singularChainComplexB ℤ X).X 3}
    (h : CyclicTower.IsTower (chainD X) (fun n => chainAct X n T) p e₀ e₁ e₂ e₃) :
    CyclicTower.IsTower (chainD Y) (fun n => chainAct Y n T') p (chainPush f 0 e₀)
      (chainPush f 1 e₁) (chainPush f 2 e₂) (chainPush f 3 e₃) := by
  refine h.map (fun n => chainPush f n) (fun n x => chainPush_chainD f n x) fun n x => ?_
  change chainPush f n (chainPush (T : C(X, X)) n x) =
    chainPush (T' : C(Y, Y)) n (chainPush f n x)
  rw [← chainPush_comp, ← chainPush_comp]
  congr 2
  ext x
  exact hf x

/-- A continuous map that intertwines two homeomorphisms intertwines their norms on chains. -/
theorem chainPush_norm {T' : Y ≃ₜ Y} (f : C(X, Y)) (hf : ∀ x, f (T x) = T' (f x)) (n : ℕ)
    (c : (singularChainComplexB ℤ X).X n) :
    chainPush f n (CyclicTower.norm (fun n => chainAct X n T) p n c) =
      CyclicTower.norm (fun n => chainAct Y n T') p n (chainPush f n c) := by
  refine CyclicTower.map_norm (fun n => chainPush f n) (fun n x => ?_) n c
  change chainPush f n (chainPush (T : C(X, X)) n x) =
    chainPush (T' : C(Y, Y)) n (chainPush f n x)
  rw [← chainPush_comp, ← chainPush_comp]
  congr 2
  ext x
  exact hf x

variable (T p) in
/-- A class of the third homology of a space is a *tower class* of a homeomorphism `T`, for the
exponent `p`, if it is the class of the cycle `N e₃` of a tower of chains over a point. -/
def IsTowerClass (a : (singularChainComplexB ℤ X).homology 3) : Prop :=
  ∃ (x : X) (e₁ : (singularChainComplexB ℤ X).X 1) (e₂ : (singularChainComplexB ℤ X).X 2)
    (e₃ : (singularChainComplexB ℤ X).X 3),
    CyclicTower.IsTower (chainD X) (fun n => chainAct X n T) p
      (singularChainComplexB.ofSimplex ℤ 0 (ContinuousMap.const _ x)) e₁ e₂ e₃ ∧
    cycleClass ℤ (singularChainComplexB ℤ X) 3
      (CyclicTower.norm (fun n => chainAct X n T) p 3 e₃) = a

/-- **Tower classes exist** in a path-connected space with vanishing first and second
homology. -/
theorem exists_isTowerClass [PathConnectedSpace X] (hT : T ^ p = 1)
    (h1 : Subsingleton ((singularChainComplexB ℤ X).homology 1))
    (h2 : Subsingleton ((singularChainComplexB ℤ X).homology 2)) :
    ∃ a, IsTowerClass T p a := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨e₁, e₂, e₃, h⟩ := exists_isTower hT h1 h2 x
  exact ⟨_, x, e₁, e₂, e₃, h, rfl⟩

/-- **Tower classes are unique modulo `p`**, in a path-connected space with vanishing first and
second homology, for a homeomorphism whose powers act trivially on the third homology. -/
theorem IsTowerClass.exists_eq_add_nsmul [PathConnectedSpace X] (hT : T ^ p = 1)
    (h1 : Subsingleton ((singularChainComplexB ℤ X).homology 1))
    (h2 : Subsingleton ((singularChainComplexB ℤ X).homology 2))
    (hT3 : ∀ (i : ℕ) (a : (singularChainComplexB ℤ X).homology 3),
      (HomologicalComplex.homologyMap (singularChainMap ℤ ((T ^ i : X ≃ₜ X) : C(X, X))) 3).hom a
        = a)
    {a a' : (singularChainComplexB ℤ X).homology 3} (ha : IsTowerClass T p a)
    (ha' : IsTowerClass T p a') : ∃ b, a' = a + p • b := by
  obtain ⟨x, e₁, e₂, e₃, h, rfl⟩ := ha
  obtain ⟨x', e₁', e₂', e₃', h', rfl⟩ := ha'
  exact exists_cycleClass_norm_eq hT h1 h2 hT3 h h'

/-- **Tower classes are natural**: a continuous map that intertwines two homeomorphisms carries
the tower classes of the first to tower classes of the second. -/
theorem IsTowerClass.map {T' : Y ≃ₜ Y} (f : C(X, Y)) (hf : ∀ x, f (T x) = T' (f x))
    (hT : T ^ p = 1) {a : (singularChainComplexB ℤ X).homology 3} (ha : IsTowerClass T p a) :
    IsTowerClass T' p ((HomologicalComplex.homologyMap (singularChainMap ℤ f) 3).hom a) := by
  obtain ⟨x, e₁, e₂, e₃, h, rfl⟩ := ha
  refine ⟨f x, chainPush f 1 e₁, chainPush f 2 e₂, chainPush f 3 e₃, ?_, ?_⟩
  · have h' := isTower_chainPush f hf h
    rwa [chainPush_point] at h'
  · rw [homologyMap_cycleClass ℤ (singularChainMap ℤ f) 3 _ (isCycle_norm hT h)]
    exact congrArg (cycleClass ℤ (singularChainComplexB ℤ Y) 3) (chainPush_norm f hf 3 e₃).symm

/-- **Tower classes of a power**: if `a` is a tower class of `T`, then `k ^ 2 • a` is a tower
class of `T ^ k`. -/
theorem IsTowerClass.pow (hT : T ^ p = 1) {a : (singularChainComplexB ℤ X).homology 3}
    (ha : IsTowerClass T p a) (k : ℕ) : IsTowerClass (T ^ k) p ((k ^ 2) • a) := by
  obtain ⟨x, e₁, e₂, e₃, h, rfl⟩ := ha
  have hdt := fun n x => chainD_chainAct T n x
  have htp := fun n => chainAct_pow_eq_one hT n
  have hfun : (fun n => chainAct X n (T ^ k)) = fun n => chainAct X n T ^ k :=
    funext fun n => map_pow (chainAct X n) T k
  refine ⟨x, (∑ i ∈ Finset.range k, chainAct X 1 T ^ i) e₁, k • e₂,
    k • (∑ i ∈ Finset.range k, chainAct X 3 T ^ i) e₃, ?_, ?_⟩
  · rw [hfun]
    exact h.pow hdt htp k
  · rw [hfun, CyclicTower.norm_pow_nsmul_sum (t := fun n => chainAct X n T) htp k 3 e₃]
    have h3 := cycleClass_smul ℤ 3 ((k ^ 2 : ℕ) : ℤ) _ (isCycle_norm hT h)
    rw [Nat.cast_smul_eq_nsmul ℤ, Nat.cast_smul_eq_nsmul ℤ] at h3
    exact h3

end Tower

end AlgebraicTopology
