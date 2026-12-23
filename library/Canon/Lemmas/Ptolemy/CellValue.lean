/-
The value of a cycle of tetrahedra decorated by tuples of a set with an action.
-/
import Canon.Lemmas.ExtendedBloch.CuspValue
import Canon.Lemmas.ExtendedBloch.Decorated.Acyclic

/-!
# Cycles of tetrahedra decorated by tuples

Let a group act on a set `X`, and let a system of tuples of elements of `X` be given, closed under
omission of entries and the action, in which finitely many tuples have a common cone point. Let a prescribed element sit at every ideal point of a
completed space. A cell is a singular simplex that meets the ideal points in vertices only, with
a tuple that has the prescribed elements at the ideal vertices. An invariant function of tuples of
four that kills the alternating sums of the tuples of five takes, on a finite family of
tetrahedral cells whose faces cancel in pairs up to the action, the value of one linear map on the
projected relative chain.

Route: the comparison of equivariant chain maps of Neumann's proof, with tuples of cosets in
place of decorated simplices; neither genericity of the cells at interior points nor a choice of
lifts enters.

## Main definitions and results

* `CuspChains.TupleSystem`: systems of tuples.
* `CuspChains.BallSystem.IsTupleCell`: cells.
-/

noncomputable section

open Finsupp SingularSubdivision Set Topology EquivariantChain

namespace CuspChains

/-- A system of tuples of elements of a set with an action. -/
structure TupleSystem (G X : Type*) [Group G] [MulAction G X] where
  /-- The tuples of `k + 1` elements of the system. -/
  mem : ∀ k, (Fin (k + 1) → X) → Prop
  /-- Omission of entries stays in the system. -/
  comp_mem : ∀ {k l} {x : Fin (l + 1) → X} (e : Fin (k + 1) → Fin (l + 1)), StrictMono e →
    mem l x → mem k (x ∘ e)
  /-- The action preserves the system. -/
  smul_mem : ∀ {k} (g : G) {x : Fin (k + 1) → X}, mem k x → mem k (g • x)
  /-- Every element is a tuple of one. -/
  single_mem : ∀ y : X, mem 0 fun _ => y
  /-- Finitely many tuples have a common cone point. -/
  exists_cone : ∀ {k} (F : Finset (Fin (k + 1) → X)), (∀ x ∈ F, mem k x) →
    ∃ y, ∀ x ∈ F, mem (k + 1) (Fin.cons y x)

namespace TupleSystem

variable {G X : Type*} [Group G] [MulAction G X] (Q : TupleSystem G X)

/-- The tuples of the system of dimension `k`. -/
abbrev Simplex (k : ℕ) : Type _ :=
  {x : Fin (k + 1) → X // Q.mem k x}

/-- The action on the tuples. -/
instance (k : ℕ) : MulAction G (Q.Simplex k) where
  smul g x := ⟨g • x.1, Q.smul_mem g x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g g' x := Subtype.ext (mul_smul g g' x.1)

/-- A face of a tuple. -/
def face {k : ℕ} (x : Q.Simplex (k + 1)) (i : Fin (k + 2)) : Q.Simplex k :=
  ⟨x.1 ∘ i.succAbove, Q.comp_mem _ (Fin.strictMono_succAbove i) x.2⟩

/-- The boundary of chains of tuples. -/
def boundary (k : ℕ) : (Q.Simplex (k + 1) →₀ ℤ) →ₗ[ℤ] Q.Simplex k →₀ ℤ :=
  linearCombination ℤ fun x => ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • single (Q.face x i) 1

/-- The boundary of one tuple. -/
theorem boundary_single {k : ℕ} (x : Q.Simplex (k + 1)) :
    Q.boundary k (single x 1) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • single (Q.face x i) 1 := by
  rw [boundary, linearCombination_single, one_smul]

/-- The boundary is equivariant. -/
theorem boundary_smul {k : ℕ} (g : G) (t : Q.Simplex (k + 1) →₀ ℤ) :
    Q.boundary k (mapDomain (g • ·) t) = mapDomain (g • ·) (Q.boundary k t) := by
  suffices h : Q.boundary k ∘ₗ lmapDomain ℤ ℤ (g • ·) = lmapDomain ℤ ℤ (g • ·) ∘ₗ Q.boundary k from
    LinearMap.congr_fun h t
  refine lhom_ext fun x a => ?_
  rw [← smul_single_one, map_smul, map_smul]
  congr 1
  simp only [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single, boundary_single,
    mapDomain_finsetSum, mapDomain_smul]
  rfl

end TupleSystem

namespace BallSystem

variable {G H P M X : Type*} [Group G] [TopologicalSpace H] [MulAction G H] [MulAction G P]
  [ContinuousConstSMul G H] [TopologicalSpace M] [MulAction G X] (S : BallSystem G H P)
  (π : C(H, M)) (Q : TupleSystem G X)

/-- A singular simplex with a tuple is a cell when the tuple is in the system, the simplex meets
the ideal points in vertices only and the tuple has the prescribed elements there. -/
structure IsTupleCell (v : P → X) {k : ℕ} (σ : C(Splx k, S.Hat)) (x : Fin (k + 1) → X) :
    Prop where
  /-- The tuple is in the system. -/
  mem : Q.mem k x
  /-- A point with two nonzero coordinates is not ideal. -/
  mem_range_incl : ∀ t : Splx k, (∃ a b, a ≠ b ∧ t a ≠ 0 ∧ t b ≠ 0) → σ t ∈ range S.incl
  /-- An ideal vertex carries the prescribed element. -/
  vertex_eq : ∀ i p, σ (stdSimplex.vertex i) = S.ideal p → x i = v p

variable {S Q}

omit [ContinuousConstSMul G H] in
/-- Omission of vertices of a cell gives a cell. -/
theorem IsTupleCell.comp {v : P → X} {k l : ℕ} {σ : C(Splx l, S.Hat)} {x : Fin (l + 1) → X}
    (h : S.IsTupleCell Q v σ x) (e : Fin (k + 1) → Fin (l + 1)) (he : StrictMono e) :
    S.IsTupleCell Q v (σ.comp ⟨stdSimplex.map e, stdSimplex.continuous_map e⟩) (x ∘ e) := by
  classical
  have key : ∀ (t : Splx k) (a : Fin (k + 1)), stdSimplex.map e t (e a) = t a := fun t a => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_single_of_mem a (by simp) fun c hc hne =>
        (hne (he.injective (Finset.mem_filter.1 hc).2)).elim]
  refine ⟨Q.comp_mem e he h.mem, fun t ⟨a, b, hab, ha, hb⟩ => h.mem_range_incl _
    ⟨e a, e b, fun h' => hab (he.injective h'), ?_, ?_⟩, fun j p hp => h.vertex_eq (e j) p ?_⟩
  iterate 2
    show stdSimplex.map e t (e _) ≠ 0
    rw [key]
    assumption
  rw [← hp]
  exact congrArg σ (stdSimplex.map_vertex e j).symm

/-- Translates of cells are cells. -/
theorem IsTupleCell.smul {v : P → X} (hv : ∀ (g : G) p, v (g • p) = g • v p) {k : ℕ}
    {σ : C(Splx k, S.Hat)} {x : Fin (k + 1) → X} (h : S.IsTupleCell Q v σ x) (g : G) :
    S.IsTupleCell Q v (g • σ) (g • x) := by
  refine ⟨Q.smul_mem g h.mem, fun t ht => (S.smul_mem_range_incl g (σ t)).2 (h.mem_range_incl t ht),
    fun i p hp => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, g • q = p := ⟨g⁻¹ • p, smul_inv_smul g p⟩
  have hq : σ (stdSimplex.vertex i) = S.ideal q := smul_left_cancel g hp
  rw [Pi.smul_apply, h.vertex_eq i q hq, hv]

variable (S Q)

/-- **The value of a given chain map on a cycle of decorated tetrahedra.** A chain map `Φ` of the
relative complex and a chain map `ψ` of the tuples to an exact complex, with the same values at
the ideal points and at their prescribed elements, give one linear map of the projected relative
chains, which is the value of `Φ` on them and of `ψ` on the tuples of the cells of a cycle. -/
theorem exists_tupleCycle_value_of_chainMap (hfree : ∀ (g : G) (x : H), g • x = x → g = 1)
    (hπ : IsCoveringMap π) (hsurj : Function.Surjective π)
    (hfib : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) (v : P → X)
    (hv : ∀ (g : G) p, v (g • p) = g • v p)
    {T : ℕ → Type*} [∀ n, AddCommGroup (T n)] [∀ n, DistribMulAction G (T n)]
    {δ : ∀ n, T (n + 1) →+ T n} {ε' : T 0 →+ ℤ}
    (hδ : ∀ n (g : G) t, δ n (g • t) = g • δ n t)
    (hexact : ∀ n t, δ n t = 0 → ∃ u, δ (n + 1) u = t)
    (hexact₀ : ∀ t, ε' t = 0 → ∃ u, δ 0 u = t)
    (Φ : ∀ k, S.Simplex k → T k) (hΦ : IsChainMap (G := G) S.boundary δ Φ)
    (hΦε : ∀ s, ε' (Φ 0 s) = 1)
    (ψ : ∀ k, Q.Simplex k → T k)
    (hψ : IsChainMap (G := G) (fun k x => Q.boundary k (single x 1)) δ ψ)
    (hψε : ∀ x, ε' (ψ 0 x) = 1)
    (hψv : ∀ p, ψ 0 ⟨fun _ => v p, Q.single_mem (v p)⟩ = Φ 0 (.inr ⟨p, rfl⟩))
    {A : Type*} [AddCommGroup A] (V : T 3 →+ A)
    (hV : ∀ (g : G) t, V (g • t) = V t) (hVδ : ∀ t, V (δ 3 t) = 0) :
    ∃ W : SChain M 3 →ₗ[ℤ] A,
      (∀ e : SChain M 3, (∀ τ ∈ e.support, range τ ⊆ S.ends π) → W e = 0) ∧
      (∀ b : SChain M 4, W (sbdry M 3 b) = 0) ∧
      (∀ z : S.Simplex 3 →₀ ℤ, W (S.project π 3 z) = V (linearCombination ℤ (Φ 3) z)) ∧
      ∀ (ι : Type*) [Fintype ι] (σ : ι → C(Splx 3, S.Hat)) (x : ι → Fin 4 → X)
        (ε : ι → ℤ) (pair : ι × Fin 4 → ι × Fin 4), (∀ j, S.IsTupleCell Q v (σ j) (x j)) →
        Function.Involutive pair →
        (∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ))) →
        (∀ f, ∃ g : G, g • (σ f.1).comp (SingularSubdivision.face 2 f.2) =
            (σ (pair f).1).comp (SingularSubdivision.face 2 (pair f).2) ∧
          g • (x f.1 ∘ f.2.succAbove) = x (pair f).1 ∘ (pair f).2.succAbove) →
        (∀ hx : ∀ j, Q.mem 3 (x j),
          (∑ j, ε j • V (ψ 3 ⟨x j, hx j⟩)) = 
            W (S.project π 3 (S.toRelative 3 (∑ j, single (σ j) (ε j))))) ∧
          mapDomain (Quotient.mk'' : C(Splx 2, S.Hat) →
            MulAction.orbitRel.Quotient G C(Splx 2, S.Hat))
              (sbdry S.Hat 2 (∑ j, single (σ j) (ε j))) = 0 := by
  classical
  obtain ⟨W, hWe, hWb, hWp, hW⟩ := S.exists_value_of_chainMap π hπ hsurj hfib hδ hexact hexact₀
    Φ hΦ hΦε (n := 2) V hV hVδ
  refine ⟨W, hWe, hWb, hWp, fun ι _ σ x ε pair hcell hpair hsign hglue => ?_⟩
  -- the complex of cells
  let K : ℕ → Type _ := fun k =>
    {c : C(Splx k, S.Hat) × (Fin (k + 1) → X) // S.IsTupleCell Q v c.1 c.2}
  let _ : ∀ k, MulAction G (K k) := fun k =>
    { smul := fun g c => ⟨(g • c.1.1, g • c.1.2), c.2.smul hv g⟩
      one_smul := fun c => Subtype.ext (Prod.ext (one_smul G c.1.1) (one_smul G c.1.2))
      mul_smul := fun g g' c => Subtype.ext (Prod.ext (mul_smul g g' c.1.1) (mul_smul g g' c.1.2)) }
  let res : ∀ {k l : ℕ} (c : K l) (e : Fin (k + 1) → Fin (l + 1)), StrictMono e → K k :=
    fun c e he => ⟨(c.1.1.comp ⟨stdSimplex.map e, stdSimplex.continuous_map e⟩, c.1.2 ∘ e),
      c.2.comp e he⟩
  let d : ∀ k, K (k + 1) → K k →₀ ℤ := fun k c =>
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • single (res c i.succAbove (Fin.strictMono_succAbove i)) 1
  have hdsmul : ∀ k (g : G) (c : K (k + 1)), d k (g • c) = mapDomain (g • ·) (d k c) :=
    fun k g c => by simp only [d, mapDomain_finsetSum, mapDomain_smul, mapDomain_single]; rfl
  have hdd : ∀ k (c : K (k + 2)), linearCombination ℤ (d k) (d (k + 1) c) = 0 := fun k c => by
    refine Eq.trans ?_ (DecoratedSimplex.sum_sum_succAbove fun e : Fin (k + 1) → Fin (k + 3) =>
      if he : StrictMono e then single (res c e he) (1 : ℤ) else 0)
    simp only [d, map_sum, map_smul, linearCombination_single, Finset.smul_sum, smul_smul, one_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [dif_pos ((Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove j))]
    congr 2
    exact Subtype.ext (Prod.ext (ContinuousMap.ext fun t =>
      congrArg c.1.1 (stdSimplex.map_comp_apply _ _ t)) rfl)
  have hKfree : ∀ k (g : G) (c : K (k + 1)), g • c = c → g = 1 := fun k g c hc => by
    have hb : ∀ i : Fin (k + 2), (stdSimplex.barycenter : Splx (k + 1)) i ≠ 0 := fun i => by
      show ((Fintype.card (Fin (k + 2)) : ℝ))⁻¹ ≠ 0
      simp only [Fintype.card_fin]
      positivity
    obtain ⟨y, hy⟩ : (c.1.1 stdSimplex.barycenter : S.Hat) ∈ range S.incl :=
      c.2.mem_range_incl _ ⟨0, Fin.last (k + 1), Fin.last_pos.ne, hb _, hb _⟩
    have h' : g • c.1.1 stdSimplex.barycenter = c.1.1 stdSimplex.barycenter :=
      congrArg (fun z : K (k + 1) => z.1.1 stdSimplex.barycenter) hc
    exact hfree g y (Sum.inl_injective ((congrArg (g • ·) hy).trans (h'.trans hy.symm)))
  let cell : ι → K 3 := fun j => ⟨(σ j, x j), hcell j⟩
  have hc : mapDomain (Quotient.mk'' : K 2 → MulAction.orbitRel.Quotient G (K 2))
      (linearCombination ℤ (d 2) (∑ j, single (cell j) (ε j))) = 0 := by
    simp only [map_sum, linearCombination_single, d, Finset.smul_sum, mapDomain_finsetSum,
      smul_single, smul_eq_mul, mul_one, mapDomain_single]
    rw [← Fintype.sum_prod_type' (f := fun j (i : Fin 4) =>
      single (Quotient.mk'' (res (cell j) i.succAbove (Fin.strictMono_succAbove i)) :
        MulAction.orbitRel.Quotient G (K 2)) (ε j * (-1) ^ (i : ℕ)))]
    refine Finset.sum_involution (fun f _ => pair f) (fun f _ => ?_) (fun f _ hne he => hne ?_)
      (fun _ _ => Finset.mem_univ _) (fun f _ => hpair f)
    · obtain ⟨g, hg, hg'⟩ := hglue f
      rw [hsign f]
      have : (Quotient.mk'' (res (cell (pair f).1) (pair f).2.succAbove
          (Fin.strictMono_succAbove _)) : MulAction.orbitRel.Quotient G (K 2)) =
          Quotient.mk'' (res (cell f.1) f.2.succAbove (Fin.strictMono_succAbove _)) :=
        Quotient.sound' (MulAction.orbitRel_apply.2 ⟨g, Subtype.ext (Prod.ext hg hg')⟩)
      rw [this, ← single_add, add_neg_cancel, single_zero]
    · have := hsign f
      rw [he] at this
      rw [show ε f.1 * (-1) ^ (f.2 : ℕ) = 0 by omega, single_zero]
  have hagree : ∀ c : K 0, (∀ g : G, g • c = c → g = 1) ∨
      ∃ p, (∀ t, c.1.1 t = S.ideal p) ∧
        ψ 0 ⟨c.1.2, c.2.mem⟩ = Φ 0 (.inr ⟨p, rfl⟩) := by
    intro c
    have hsub : ∀ t : Splx 0, t = stdSimplex.vertex 0 := fun t => by
      ext l
      obtain rfl : l = 0 := Fin.ext (by omega)
      rw [stdSimplex.vertex_coe, Pi.single_eq_same]
      exact (Fin.sum_univ_one _).symm.trans (stdSimplex.sum_eq_one t)
    rcases hc0 : (c.1.1 (stdSimplex.vertex 0) : S.Hat) with y | p
    · refine Or.inl fun g hg => hfree g y (Sum.inl_injective (β := P) ?_)
      have := congrArg (fun z : K 0 => z.1.1 (stdSimplex.vertex 0)) hg
      exact (congrArg (g • ·) hc0).symm.trans (this.trans hc0)
    · refine Or.inr ⟨p, fun t => (congrArg c.1.1 (hsub t)).trans hc0, Eq.trans ?_ (hψv p)⟩
      refine congrArg (ψ 0) (Subtype.ext (funext fun l => ?_))
      obtain rfl : l = 0 := Fin.ext (by omega)
      exact c.2.vertex_eq 0 p hc0
  have h := hW K d (fun k c => c.1.1) (fun k c => ψ k ⟨c.1.2, c.2.mem⟩) hdsmul hdd hKfree
    (fun k g c => rfl)
    (fun k c => by
      simp only [sbdry_single, d, map_sum, map_smul, linearCombination_single, one_smul]
      rfl)
    ⟨fun k g c => hψ.equivariant k g ⟨c.1.2, c.2.mem⟩, fun k c => by
      rw [hψ.comm]
      simp only [Q.boundary_single, d, map_sum, map_smul, linearCombination_single, one_smul]
      rfl⟩
    (fun c => hψε _) hagree (∑ j, single (cell j) (ε j)) hc
  have hsum : (∑ j, single (σ j) (ε j) : SChain S.Hat 3) =
      linearCombination ℤ (fun c : K 3 => single c.1.1 (1 : ℤ)) (∑ j, single (cell j) (ε j)) := by
    simp [map_sum, linearCombination_single, cell]
  refine ⟨fun hx => ?_, ?_⟩
  · rw [hsum, ← h]
    simp [map_sum, linearCombination_single, cell]
  · have hpush : sbdry S.Hat 2 (∑ j, single (σ j) (ε j)) =
        linearCombination ℤ (fun c : K 2 => single c.1.1 (1 : ℤ))
          (linearCombination ℤ (d 2) (∑ j, single (cell j) (ε j))) := by
      simp only [map_sum, linearCombination_single, d, map_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_single_one (σ j), map_smul, sbdry_single, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_smul]
      rfl
    rw [hpush, ← lmapDomain_apply ℤ ℤ, apply_linearCombination]
    refine linearCombination_eq_zero_of_mapDomain_eq_zero _ (fun g c => ?_) hc
    simp only [Function.comp_apply, lmapDomain_apply, mapDomain_single]
    exact congrArg (single · (1 : ℤ)) (Quotient.sound' (MulAction.orbitRel_apply.2 ⟨g, rfl⟩))


end BallSystem

end CuspChains

end
