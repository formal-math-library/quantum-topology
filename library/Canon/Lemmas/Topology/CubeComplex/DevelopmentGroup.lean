/-
The fundamental group of a developed cube complex.
-/
import Canon.Lemmas.Topology.CubeComplex.DevelopmentContraction
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# The fundamental group of a developed cube complex

The lift of a loop at the base vertex to the covering space of a developing labelling ends at a
reached label, and the loop is null-homotopic when that label is `1`. So the inverse of this label
is an injective homomorphism of the fundamental group onto the labels of the closed edge paths.
A connected cube complex is path connected, so the same holds at every base point.
-/

noncomputable section

universe u w

open Set

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X}

/-- The unit interval is path connected. -/
theorem pathConnectedSpace_unitInterval : PathConnectedSpace unitInterval :=
  isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)

/-- A connected cube complex is path connected. -/
theorem pathConnectedSpace_of_connectedSpace (K : CubeComplex X) [ConnectedSpace X] :
    PathConnectedSpace X := by
  have := pathConnectedSpace_unitInterval
  have hcell : ∀ (n : ℕ) (e : K.cell n) (y z : Cube n), Joined (K.map e y) (K.map e z) :=
    fun n e y z => (PathConnectedSpace.joined y z).map (K.map e).continuous
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  have hclosed : ∀ q : Prop, IsClosed {y : X | Joined x₀ y ↔ q} := fun q =>
    K.isClosed_of_preimage _ fun n e => by
      rcases (K.map e ⁻¹' {y | Joined x₀ y ↔ q}).eq_empty_or_nonempty with h | ⟨y, hy⟩
      · rw [h]; exact isClosed_empty
      · convert isClosed_univ
        refine eq_univ_of_forall fun z => Iff.trans ⟨fun h => ?_, fun h => ?_⟩ hy
        · exact h.trans (hcell n e z y)
        · exact h.trans (hcell n e y z)
  have huniv : {y | Joined x₀ y} = univ := by
    refine IsClopen.eq_univ ⟨by simpa using hclosed True, ?_⟩ ⟨x₀, Joined.refl x₀⟩
    rw [← isClosed_compl_iff]
    simpa [Set.compl_ofPred] using hclosed False
  exact ⟨‹ConnectedSpace X›.toNonempty, fun y z =>
    ((huniv ▸ mem_univ y : y ∈ {y | Joined x₀ y})).symm.trans
      (huniv ▸ mem_univ z : z ∈ {y | Joined x₀ y})⟩

namespace Labelling

variable {G : Type w} [Group G] (Λ : K.Labelling G)

/-- The two ends of an edge of the covering space are joined. -/
theorem joined_step {p q : X × G} (h : Λ.Step p q) :
    Joined (⟨p.1, p.2⟩ : Λ.Cover) ⟨q.1, q.2⟩ := by
  obtain ⟨a, h1, h2, h3⟩ := h
  let c : Fin 1 → Bool := fun _ => a.2
  have ha : K.side a.1 c 0 = a := by
    refine (IsEdgeAt.eq_side fun t => ?_).symm
    congr 1
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [c]
  set k := p.2 * (Λ.cornerLabel a.1 c)⁻¹
  have e1 : Λ.cubePoint a.1 k (corner c) = ⟨p.1, p.2⟩ := by
    rw [cubePoint, Λ.offset_corner, ← K.origin_side a.1 c 0, ha, h1]
    simp [k]
  have e2 : Λ.cubePoint a.1 k (corner (Function.update c 0 (!c 0))) = ⟨q.1, q.2⟩ := by
    rw [cubePoint, Λ.offset_corner, ← K.origin_reverse_side a.1 c 0, ha, h2,
      Λ.cornerLabel_update, sideLabel, ha, h3]
    simp [k, mul_assoc]
  rw [← e1, ← e2]
  have := pathConnectedSpace_unitInterval
  exact (PathConnectedSpace.joined _ _).map (Λ.continuous_cubePoint a.1 k)

/-- A reached vertex is joined to the base point in the covering space. -/
theorem Reach.joined {x₀ v : X} {g : G} (h : Λ.Reach x₀ v g) :
    Joined (Λ.basePoint x₀) ⟨v, g⟩ := by
  suffices ∀ q : X × G, Relation.ReflTransGen Λ.Step (x₀, 1) q →
      Joined (Λ.basePoint x₀) ⟨q.1, q.2⟩ from this (v, g) h
  intro q hq
  induction hq with
  | refl => exact Joined.refl _
  | tail _ hs ih => exact ih.trans (Λ.joined_step hs)

variable {Λ}

/-- **The fundamental group of a developed complex** at the base vertex maps injectively onto the
labels of closed edge paths. -/
theorem IsDeveloping.exists_injective_hom_vertexPoint (hK : K.IsNonpositivelyCurved)
    {v : K.cell 0} {len : G → ℕ} (hD : Λ.IsDeveloping (K.vertexPoint v) len) :
    ∃ f : FundamentalGroup X (K.vertexPoint v) →* G, Function.Injective f ∧
      ∀ g, g ∈ f.range ↔ Λ.Reach (K.vertexPoint v) (K.vertexPoint v) g := by
  have cov := Λ.isCoveringMap_base
  set x₀ := K.vertexPoint v
  let b : (Cover.base : Λ.Cover → X) ⁻¹' {x₀} := ⟨Λ.basePoint x₀, rfl⟩
  let lbl : Path.Homotopic.Quotient x₀ x₀ → G := fun γ => (cov.monodromy γ b).1.label
  have hbase : ∀ (γ : Path.Homotopic.Quotient x₀ x₀) (e : _), (cov.monodromy γ e).1.base = x₀ :=
    fun γ e => (cov.monodromy γ e).2
  have htrans : ∀ γ δ, lbl (γ.trans δ) = lbl γ * lbl δ := by
    intro γ δ
    induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
    have hk : (cov.monodromy γ b).1 = Λ.translate (lbl γ) (Λ.basePoint x₀) :=
      Cover.ext (hbase γ b) (mul_one _).symm
    have h1 : δ 0 = (Λ.basePoint x₀).base := δ.source
    have h2 : δ 0 = (cov.monodromy γ b).1.base := δ.source.trans (hbase γ b).symm
    have key : cov.liftPath δ (cov.monodromy γ b).1 h2 =
        (⟨Λ.translate (lbl γ), Λ.continuous_translate _⟩ : C(Λ.Cover, Λ.Cover)).comp
          (cov.liftPath δ (Λ.basePoint x₀) h1) := by
      refine ((cov.eq_liftPath_iff' (γ_0 := h2)).2 ⟨?_, ?_⟩).symm
      · funext t
        exact congrFun (cov.liftPath_lifts δ _ h1) t
      · simp [cov.liftPath_zero, hk]
    change (cov.monodromy (γ.trans (.mk δ)) b).1.label = _
    rw [cov.monodromy_trans_apply]
    exact congrArg (fun z : C(unitInterval, Λ.Cover) => (z 1).label) key
  let f : FundamentalGroup X x₀ →* G :=
    { toFun := fun γ => (lbl γ)⁻¹
      map_one' := by
        change (cov.monodromy (Path.Homotopic.Quotient.refl x₀) b).1.label⁻¹ = 1
        rw [cov.monodromy_refl]
        exact inv_one
      map_mul' := fun γ δ => by
        rw [FundamentalGroup.mul_def, htrans, mul_inv_rev] }
  refine ⟨f, (injective_iff_map_eq_one f).2 fun γ hγ => ?_, fun g => ⟨?_, fun hg => ?_⟩⟩
  · change (lbl γ)⁻¹ = 1 at hγ
    rw [inv_eq_one] at hγ
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep γ
    have h1 : γ 0 = (Λ.basePoint x₀).base := γ.source
    let Γ : Path (Λ.basePoint x₀) (Λ.basePoint x₀) :=
      ⟨cov.liftPath γ (Λ.basePoint x₀) h1, cov.liftPath_zero .., Cover.ext
        ((congrFun (cov.liftPath_lifts γ _ h1) 1).trans γ.target) hγ⟩
    have hmap : Γ.map cov.continuous = γ :=
      Path.ext (cov.liftPath_lifts γ _ h1)
    rw [FundamentalGroup.one_def, ← Path.Homotopic.Quotient.mk_refl]
    refine Path.Homotopic.Quotient.eq.2 ?_
    have := (hD.homotopic_refl hK v Γ).map ⟨Cover.base, cov.continuous⟩
    rw [← hmap]
    exact this
  · rintro ⟨γ, rfl⟩
    refine Reach.inv Λ ?_
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep γ
    have h1 : γ 0 = (Λ.basePoint x₀).base := γ.source
    have hmem : cov.liftPath γ (Λ.basePoint x₀) h1 1 ∈ Λ.reachedOn x₀ univ :=
      (isPreconnected_range (cov.liftPath γ (Λ.basePoint x₀) h1).continuous).subset_isClopen
        ⟨Λ.isClosed_reachedOn x₀ univ, Λ.isOpen_reachedOn_univ x₀⟩
        ⟨_, mem_range_self 0, by rw [cov.liftPath_zero]; exact Λ.basePoint_mem v (mem_univ _)⟩
        (mem_range_self 1)
    obtain ⟨m, e, z, hz, hzb, hr, -⟩ := hmem
    have hv : K.map e z = K.map v fun i => i.elim0 :=
      hzb.trans ((congrFun (cov.liftPath_lifts γ _ h1) 1).trans γ.target)
    have hm := K.eq_of_interior_eq hz (fun i => i.elim0) hv
    simp only [Sigma.mk.injEq] at hm
    obtain ⟨rfl, hm⟩ := hm
    simp only [heq_eq_eq, Prod.mk.injEq] at hm
    obtain ⟨rfl, -⟩ := hm
    rwa [Subsingleton.elim (corner (n := 0) fun _ => false) fun i => i.elim0] at hr
  · obtain ⟨Γ⟩ := Reach.joined Λ (Reach.inv Λ hg)
    refine ⟨Path.Homotopic.Quotient.mk (Γ.map cov.continuous), ?_⟩
    change ((cov.monodromy _ b).1.label)⁻¹ = g
    have := cov.monodromy_map (Path.Homotopic.Quotient.mk Γ)
    rw [← Path.Homotopic.Quotient.mk_map] at this
    exact (congrArg (fun z : Λ.Cover => z.label⁻¹) (congrArg Subtype.val this)).trans (inv_inv g)

/-- The fundamental group of a connected developed complex at any base point. -/
theorem IsDeveloping.exists_injective_hom [ConnectedSpace X] (hK : K.IsNonpositivelyCurved)
    {v : K.cell 0} {len : G → ℕ} (hD : Λ.IsDeveloping (K.vertexPoint v) len) (x : X) :
    ∃ f : FundamentalGroup X x →* G, Function.Injective f ∧
      ∀ g, g ∈ f.range ↔ Λ.Reach (K.vertexPoint v) (K.vertexPoint v) g := by
  have := K.pathConnectedSpace_of_connectedSpace
  obtain ⟨f, hf, hr⟩ := hD.exists_injective_hom_vertexPoint hK
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (K.vertexPoint v)
  refine ⟨f.comp e.toMonoidHom, hf.comp e.injective, fun g => ?_⟩
  rw [← hr, MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective, ← MonoidHom.range_eq_map]

end Labelling

end CubeComplex
