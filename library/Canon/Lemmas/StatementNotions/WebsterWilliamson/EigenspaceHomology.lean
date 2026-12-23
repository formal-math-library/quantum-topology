import Canon.Lemmas.StatementNotions.WebsterWilliamson.LayerHomology
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Generalised eigenspaces of the operator of a tower

The operator that separates the degrees of a Koszul tower acts on the groups of the first object of
the tower. Its generalised eigenspaces there are the layers, so they compute triply graded homology.
-/

open CategoryTheory Limits Pretriangulated

namespace StatementNotions.WebsterWilliamson

universe v u w w'

/-- A linear map that commutes with two operators respects their generalised eigenspaces. -/
theorem map_mem_maxGenEigenspace {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {f : Module.End k V} {g : Module.End k W} (φ : V →ₗ[k] W)
    (h : ∀ x, φ (f x) = g (φ x)) {α : k} {x : V} (hx : x ∈ f.maxGenEigenspace α) :
    φ x ∈ g.maxGenEigenspace α := by
  obtain ⟨n, hn⟩ := (f.mem_maxGenEigenspace α x).1 hx
  have h1 : (g - α • 1) ∘ₗ φ = φ ∘ₗ (f - α • 1) := LinearMap.ext fun y => by simp [h]
  refine (g.mem_maxGenEigenspace α _).2 ⟨n, ?_⟩
  exact (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute h1 n) x).trans
    ((congrArg φ hn).trans (map_zero φ))

namespace LayeredTower

variable {k : Type u} [Field k] (T : LayeredTower.{u, v} k)

/-- The boundary maps are injective on the generalised eigenspaces of the scalars of all degrees but
their own. -/
theorem eq_zero_of_bound_eq_zero {j : ℕ} {a a' : ℤ} (h : a + 1 = a') {α : k} (hα : α ≠ T.μ a)
    {x : T.N j a} (hx : x ∈ (T.op j a).maxGenEigenspace α) (h0 : T.bound j a a' h x = 0) :
    x = 0 := by
  obtain ⟨e, rfl⟩ := (T.exact_proj_bound j a a' h x).1 h0
  exact Submodule.disjoint_def.1 ((T.op j a).disjoint_genEigenspace hα ⊤ 1) _ hx
    (Module.End.mem_eigenspace_iff.2 (T.op_proj j a e))

variable (a : ℕ → ℤ) (ha : ∀ j, a j + 1 = a (j + 1))

theorem iter_op (j : ℕ) (x : T.N 0 (a 0)) :
    T.iter a ha j (T.op 0 (a 0) x) = T.op j (a j) (T.iter a ha j x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg (T.bound j _ _ (ha j)) ih).trans (T.bound_op j _ _ (ha j) _)

include ha

theorem maxGenEigenspace_eq_bot_of_forall_le {j : ℕ} {α : k} (hα : ∀ i, j ≤ i → α ≠ T.μ (a i)) :
    (T.op j (a j)).maxGenEigenspace α = ⊥ := by
  obtain ⟨m, hm⟩ := T.exists_eq_zero
  refine (Submodule.eq_bot_iff _).2 ?_
  induction h : m - j generalizing j with
  | zero => exact fun x _ => hm j _ x (by omega)
  | succ r ih =>
    exact fun x hx => T.eq_zero_of_bound_eq_zero (ha j) (hα j le_rfl) hx
      (ih (fun i hi => hα i (by omega)) (by omega) _
        (map_mem_maxGenEigenspace _ (T.bound_op j _ _ (ha j)) hx))

/-- The operator has no other eigenvalues than the scalars of the degrees `a j`. -/
theorem maxGenEigenspace_eq_bot {α : k} (hα : ∀ j, α ≠ T.μ (a j)) :
    (T.op 0 (a 0)).maxGenEigenspace α = ⊥ :=
  T.maxGenEigenspace_eq_bot_of_forall_le a ha fun i _ => hα i

theorem μ_ne {i j : ℕ} (h : i ≠ j) : T.μ (a i) ≠ T.μ (a j) :=
  (T.μ_injective.comp
    (strictMono_nat_of_lt_succ fun j => ha j ▸ lt_add_one (a j)).injective).ne h

variable {j : ℕ} {x : T.N 0 (a 0)} (hx : x ∈ (T.op 0 (a 0)).maxGenEigenspace (T.μ (a j)))

include hx

/-- The iterated boundary maps send a generalised eigenspace to the image of its layer. -/
theorem exists_proj_eq_iter : ∃ e, T.proj j (a j) e = T.iter a ha j x := by
  refine (T.exact_proj_bound j _ _ (ha j) _).1 ?_
  have h1 := map_mem_maxGenEigenspace _ (T.iter_op a ha (j + 1)) hx
  rwa [T.maxGenEigenspace_eq_bot_of_forall_le a ha fun i hi => T.μ_ne a ha (by omega)] at h1

/-- The iterated boundary maps are injective on a generalised eigenspace up to its layer. -/
theorem eq_zero_of_iter_eq_zero {i : ℕ} (hi : i ≤ j) (h : T.iter a ha i x = 0) : x = 0 := by
  induction i with
  | zero => exact h
  | succ i ih =>
    exact ih (by omega) (T.eq_zero_of_bound_eq_zero (ha i) (T.μ_ne a ha (by omega))
      (map_mem_maxGenEigenspace _ (T.iter_op a ha i) hx) h)

end LayeredTower

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {k : Type} [Field k]
  {N : C ⥤ CochainComplex (ModuleCat.{w'} k) ℤ} [∀ c, (position N c).IsHomological]
  [∀ c, (position N c).ShiftSequence ℤ] {E : C} {n : ℕ} {K : ClassFamily E n} {r : ℤ}
  {T : TriangleTower (koszulD (K.xl - K.xr))} (hT : ∃ m, ∀ j, m ≤ j → IsZero (T.N j))
  (O : ∀ c, T.Operator (position N c)) {U : C} (e : T.N 0 ≅ U)
  (F : ∀ c, Module.End k ((N.obj U).X c))
  (hF : ∀ c x, start (position N c) e (F c x) = (O c).op 0 0 (start (position N c) e x))

include hT hF

/-- **The cohomology of the eigenspaces.** The complex of the generalised eigenspaces for the scalar
of the degree `j` has the triply graded homology with `j` Koszul generators as its cohomology. -/
theorem nonempty_layer_homology_equiv {B : Soergel.BimoduleComplex k n} {p : ℤ}
    (M : OuterComplex.Model ((K.operators r).outer N) B p) {j : ℕ} {s : ℤ} (hs : s + r = -j)
    {G : CochainComplex (ModuleCat.{w'} k) ℤ} (ι : G ⟶ N.obj U)
    (hι : ∀ c, Function.Injective (ι.f c))
    (hG : ∀ c, LinearMap.range (ι.f c).hom = (F c).maxGenEigenspace ((O c).μ j)) (c : ℤ) :
    Nonempty (G.homology c ≃ₗ[k] Soergel.tripleHomology B j (s + p) c) := by
  have h0 : (-2 : ℤ) * j + j = s + r := by omega
  have ha : ∀ i : ℕ, (i : ℤ) + 1 = (i + 1 : ℕ) := fun i => (Nat.cast_succ i).symm
  let L (c : ℤ) := (O c).layered hT
  let left (c : ℤ) : G.X c →ₗ[k] (L c).N j j :=
    (L c).iter (fun i => i) ha j ∘ₗ start (position N c) e ∘ₗ (ι.f c).hom
  let P (c : ℤ) := LinearMap.eqLocus (left c ∘ₗ LinearMap.fst k _ _)
    ((L c).proj j j ∘ₗ LinearMap.snd k _ _)
  have hmem (c : ℤ) (x : G.X c) : start (position N c) e (ι.f c x) ∈
      ((L c).op 0 (0 : ℕ)).maxGenEigenspace ((L c).μ j) :=
    map_mem_maxGenEigenspace _ (hF c) (hG c ▸ LinearMap.mem_range_self (ι.f c).hom x)
  have hD {c c' : ℤ} (hc : c + 1 = c') z (hz : z ∈ P c) :
      ((G.d c c').hom z.1, (shiftTrans (differential N c c') (j : ℤ)).app _ z.2) ∈ P c' := by
    have h1 := congrArg (start (position N c') e)
      (ConcreteCategory.congr_hom (ι.comm c c') z.1).symm
    have h2 := start_shiftTrans e (differential N c c') (ι.f c z.1)
    have h3 := congrArg ((L c').iter (fun i => i) ha j) (h1.trans h2)
    have h4 := iter_shiftTrans (differential N c c') (O c) (O c') hT (fun i => i) ha j
      (start _ e (ι.f c z.1))
    have h5 := ConcreteCategory.congr_hom
      ((shiftTrans (differential N c c') (j : ℤ)).naturality (T.proj j)) z.2
    exact h3.trans (h4.trans ((congrArg _ hz).trans h5))
  let DP {c c' : ℤ} (hc : c + 1 = c') : P c →ₗ[k] P c' :=
    LinearMap.restrict ((G.d c c').hom.prodMap
      ((shiftTrans (differential N c c') (j : ℤ)).app _).hom) (hD hc)
  have hf (c : ℤ) (y) : ∃ x ∈ P c, x.1 = y := by
    obtain ⟨x, hx⟩ := (L c).exists_proj_eq_iter (fun i => i) ha (hmem c y)
    exact ⟨(y, x), hx.symm, rfl⟩
  have hg (c : ℤ) (z) : (∃ x : P c, x.1.2 = z) ↔ z ∈ (L c).cycles (fun i => i) j := by
    refine ⟨fun ⟨x, hx⟩ => ((L c).mem_cycles_iff _ ha j z).2
      ⟨_, x.2.trans (congrArg ((L c).proj j j) hx)⟩, fun hz => ?_⟩
    obtain ⟨x, hx, h1⟩ := (L c).exists_eigenvector_of_mem_cycles _ ha hz
    obtain ⟨x, rfl⟩ := (start_bijective e).2 x
    have h2 : F c x = (O c).μ j • x :=
      (start_bijective e).1 ((hF c x).trans (hx.trans (map_smul _ _ _).symm))
    obtain ⟨y, rfl⟩ := (hG c).ge (Module.End.eigenspace_le_maxGenEigenspace
      (Module.End.mem_eigenspace_iff.2 h2))
    exact ⟨⟨(y, z), h1⟩, rfl⟩
  have hφ (c : ℤ) (x : P c) : x.1.1 = 0 ↔
      ∃ y, ((position N c).shift (j : ℤ)).map (koszulD (K.xl - K.xr) j) y = x.1.2 := by
    have h1 (y : ((position N c).shift (j : ℤ)).obj (koszulObj E n (j + 1))) :
        (L c).d j j y = ((position N c).shift (j : ℤ)).map (koszulD (K.xl - K.xr) j) y := by
      rw [← T.proj_incl j, Functor.map_comp]
      rfl
    have h2 : x.1.1 = 0 ↔ left c x.1.1 = 0 := by
      refine ⟨fun h => (congrArg _ h).trans (map_zero _), fun h => ?_⟩
      refine (map_eq_zero_iff (ι.f c).hom (hι c)).1 ?_
      refine (map_eq_zero_iff (start (position N c) e) (start_bijective e).1).1 ?_
      exact (L c).eq_zero_of_iter_eq_zero (fun i => i) ha (hmem c x.1.1) le_rfl h
    exact h2.trans ((Eq.congr_left x.2).trans (((L c).mem_range_d_iff j j x.1.2).symm.trans
      (exists_congr fun y => Eq.congr_left (h1 y))))
  obtain ⟨E⟩ := M.nonempty_tripleHomology_equiv j s (G := fun c => G.X c)
    (fun {c c'} _ => (G.d c c').hom) DP
    (fun c => LinearMap.fst k _ _ ∘ₗ (P c).subtype)
    (fun c => (chainEquiv K c j h0).toLinearMap ∘ₗ LinearMap.snd k _ _ ∘ₗ (P c).subtype)
    (fun c y => by
      obtain ⟨x, hx, rfl⟩ := hf c y
      exact ⟨⟨x, hx⟩, rfl⟩)
    (fun {c c'} hc x => rfl)
    (fun hc x => chainEquiv_differential K hc j h0 x.1.2)
    (fun c z => by
      obtain ⟨z, rfl⟩ := (chainEquiv K c j h0).surjective z
      refine Iff.trans ?_ ((hg c z).trans (mem_cycles_iff_koszul hT O c h0 z))
      exact exists_congr fun x => (chainEquiv K c j h0).injective.eq_iff)
    (fun c x => by
      have h1 : (-2 : ℤ) * (j + 1 : ℕ) + j = s - 2 + r := by push_cast; omega
      have h2 := chainEquiv_koszulD (N := N) K c j h1 h0 (sub_add_cancel s 2)
      refine (hφ c x).trans
        ⟨fun ⟨y, hy⟩ => ⟨_, (h2 y).symm.trans (congrArg _ hy)⟩, fun ⟨y, hy⟩ => ?_⟩
      obtain ⟨y, rfl⟩ := (chainEquiv K c (j + 1) h1).surjective y
      exact ⟨y, (chainEquiv K c j h0).injective ((h2 y).trans hy)⟩) c
  exact ⟨homologyQuotient _ c ≪≫ₗ E⟩

end StatementNotions.WebsterWilliamson
