/-
The planes of the halves of faces from a solution of the gluing step.
-/
import Canon.Lemmas.Kleinian.Gluing.DeformedWall
import Canon.Lemmas.Manifold3.Pattern.Step.Halves
import Canon.Lemmas.Manifold3.Pattern.Step.Partner
import Canon.Lemmas.Manifold3.Pattern.Step.SignTransport
import Canon.Lemmas.Manifold3.Pattern.Step.Tiles

/-!
# The planes of the halves

A solution of the gluing data of a tree of pieces deforms the planes of the kept faces at the
representative vertices.  The representation of the parent on the tree carries them to all
vertices, the result not depending on the translation used, as a deformed plane is unique and
moves with the group.  The planes so placed are planes of halves, and with an isotopy to each
homeomorphism of the solution three of them at one vertex show the sign of the parent.

## Main definitions

* `Manifold3.Pattern.TreeOfPieces.Representatives.IsPlace`: the plane of a half.

## Main results

* `Manifold3.Pattern.TreeOfPieces.Representatives.exists_isHalfPlaces`: the planes.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open CoxeterExtension Set Hyperbolic Kleinian.Gluing
open scoped MatrixGroups

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  {𝒯 : TreeOfPieces G D σ V K N} (hD : IsInvariant G D)
  (R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))

/-- The plane of a kept face in the realisation of its child. -/
def keptPlane (x : V) (k : 𝒯.Kept x) : Wall := (R x).wall (𝒯.keptFace x k)

/-- Its reflection is in the group of the kept faces. -/
theorem refl_keptPlane_mem (x : V) (k : 𝒯.Kept x) :
    (keptPlane R x k).refl ∈ 𝒯.keptGroup R x :=
  ⟨gen (𝒯.isInvariant_keptGraph x) k, 𝒯.keptHom_gen R x k⟩

/-- The plane of a moved kept face is the moved plane. -/
theorem value_keptPlane_smul (x : V) (γ : MulAction.stabilizer G x) (k : 𝒯.Kept x)
    (p : UpperHalfSpace) :
    (keptPlane R x (γ • k)).value ((R x).φ γ p) = (keptPlane R x k).value p :=
  (R x).value_smul γ (𝒯.keptFace x k) p

/-- Planes of kept faces that are not adjacent have disjoint caps. -/
theorem disjoint_cap_keptPlane (x : V) {k k' : 𝒯.Kept x} (hne : k ≠ k')
    (hadj : ¬ 𝒯.D'.Adj (.inl k.1) (.inl k'.1)) :
    Disjoint (keptPlane R x k).cap (keptPlane R x k').cap :=
  Set.disjoint_left.2 fun _ hz hz' => hadj (((R x).inner_wall_eq_zero_iff _ _).1
    ((R x).walls.inner_eq_zero_of_idealValue (i := 𝒯.keptFace x k) (k := 𝒯.keptFace x k') hz
      (fun e => hne (Subtype.ext (Sum.inl_injective (congrArg Subtype.val e))))
      (le_of_lt (show _ < (0 : ℝ) from hz'))))

include hD in
/-- The reflections of two kept faces that are not adjacent generate an infinite dihedral
group. -/
theorem not_isOfFinOrder_refl_keptPlane (x : V) {k k' : 𝒯.Kept x} (hne : k ≠ k')
    (hadj : ¬ 𝒯.D'.Adj (.inl k.1) (.inl k'.1)) :
    ¬ IsOfFinOrder ((keptPlane R x k).refl * (keptPlane R x k').refl) := by
  intro hfin
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  rw [keptPlane, keptPlane, ← 𝒯.keptHom_gen R x k, ← 𝒯.keptHom_gen R x k', ← map_mul, ← map_pow,
    map_eq_one_iff _ (𝒯.keptHom_injective R x)] at e
  have e' := congrArg (𝒯.keptToParent hD x) e
  rw [map_pow, map_mul, map_one, keptToParent_gen, keptToParent_gen] at e'
  exact not_isOfFinOrder_gen_mul_gen hD
    (fun h => hne (Subtype.ext (𝒯.old_injective (k.2.trans k'.2.symm) h)))
    (fun h => hadj ((𝒯.adj_old (k.2.trans k'.2.symm)).2 h))
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, e'⟩)

namespace Representatives

variable {I J : Type} (r : 𝒯.Representatives I J) (f : J → OnePoint ℂ → OnePoint ℂ)
  (sol : (r.gluingData R (r.discs R) f).Solution)
  (φ : Ext hD →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (cj : I → UpperHalfSpace ≃ᵢ UpperHalfSpace)

/-- The plane of a half: the deformed plane of a kept face at a representative vertex, carried
along by an element that moves that face to the half. -/
def IsPlace (k : K) (v : Wall) : Prop :=
  ∃ (i : I) (h : G) (k₀ : 𝒯.Kept (r.vert i)) (w₀ : Wall), h • k₀.1 = k ∧
    sol.IsDeformedWall i (keptPlane R _ k₀) w₀ ∧
    ∀ p, v.value (φ (incl hD h) (cj i p)) = w₀.value p

variable {r f sol φ cj}

/-- Every half has a plane. -/
theorem exists_isPlace (hv : (r.gluingData R (r.discs R) f).IsValid) (k : K) :
    ∃ v, IsPlace hD R r f sol φ cj k v := by
  obtain ⟨i, h, hh⟩ := r.exists_vert (𝒯.kv k)
  let k₀ : 𝒯.Kept (r.vert i) := ⟨h⁻¹ • k, by rw [𝒯.kv_smul, inv_smul_eq_iff, hh]⟩
  obtain ⟨w₀, hw₀⟩ := sol.exists_isDeformedWall hv (i := i) (refl_keptPlane_mem R _ k₀)
  obtain ⟨v, hv'⟩ := Wall.exists_value_apply_eq (φ (incl hD h) * cj i) w₀
  exact ⟨v, i, h, k₀, w₀, smul_inv_smul h k, hw₀, hv'⟩

variable (hconj : ∀ i (z : Ext (𝒯.isInvariant_keptGraph (r.vert i))),
  φ (𝒯.keptToParent hD _ z) = cj i * sol.ρ i ⟨𝒯.keptHom R _ z, ⟨z, rfl⟩⟩ * (cj i)⁻¹)
include hconj

/-- **A plane of a half may be read at every translation.** -/
theorem IsPlace.exists_at {k : K} {v : Wall} (hk : IsPlace hD R r f sol φ cj k v) {i : I} {h : G}
    (k₀ : 𝒯.Kept (r.vert i)) (he : h • k₀.1 = k) :
    ∃ w₀, sol.IsDeformedWall i (keptPlane R _ k₀) w₀ ∧
      ∀ p, v.value (φ (incl hD h) (cj i p)) = w₀.value p := by
  obtain ⟨i', h', k', w', he', hw', hval⟩ := hk
  have hvert : (h⁻¹ * h') • r.vert i' = r.vert i := by
    have := congrArg 𝒯.kv (he'.trans he.symm)
    rw [𝒯.kv_smul, 𝒯.kv_smul, k'.2, k₀.2] at this
    rw [mul_smul, this, inv_smul_smul]
  obtain rfl := r.eq_of_smul_vert _ _ _ hvert
  set γ : MulAction.stabilizer G (r.vert i') := ⟨h⁻¹ * h', hvert⟩
  have hk₀ : γ • k' = k₀ := Subtype.ext (by
    show (h⁻¹ * h') • k'.1 = k₀.1
    rw [mul_smul, he', ← he, inv_smul_smul])
  let g : (r.gluingData R (r.discs R) f).G i' :=
    ⟨𝒯.keptHom R _ (incl (𝒯.isInvariant_keptGraph _) γ), ⟨_, rfl⟩⟩
  have hg : (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) = (R (r.vert i')).φ γ :=
    𝒯.keptHom_incl R _ γ
  obtain ⟨w₀, hw₀⟩ := Wall.exists_value_apply_eq (sol.ρ i' g) w'
  refine ⟨w₀, hw'.transport g (fun p => by rw [hg, ← hk₀, value_keptPlane_smul]) hw₀, fun p => ?_⟩
  obtain ⟨q, rfl⟩ := (sol.ρ i' g).surjective p
  have hc : φ (incl hD h) * cj i' * sol.ρ i' g = φ (incl hD h') * cj i' := by
    have := hconj i' (incl (𝒯.isInvariant_keptGraph _) γ)
    rw [𝒯.keptToParent_incl, show ((γ : G)) = h⁻¹ * h' from rfl, map_mul, map_mul, map_inv,
      map_inv, inv_mul_eq_iff_eq_mul] at this
    rw [this]
    group
    rfl
  rw [hw₀, ← hval, ← IsometryEquiv.mul_apply, ← IsometryEquiv.mul_apply,
    ← IsometryEquiv.mul_apply, hc]

/-- The plane of a half is unique. -/
theorem IsPlace.eq (hv : (r.gluingData R (r.discs R) f).IsValid) {k : K} {v v' : Wall}
    (hk : IsPlace hD R r f sol φ cj k v) (hk' : IsPlace hD R r f sol φ cj k v') : v = v' := by
  obtain ⟨i, h, k₀, w₀, he, hw₀, hval⟩ := hk
  obtain ⟨w₁, hw₁, hval'⟩ := hk'.exists_at hD R hconj k₀ he
  refine Wall.ext_of_value fun p => ?_
  obtain ⟨q, rfl⟩ := (φ (incl hD h) * cj i).surjective p
  rw [IsometryEquiv.mul_apply, hval, hval', hw₀.eq hv hw₁]

/-- The reflection of the plane of a half is that of its face. -/
theorem IsPlace.refl_eq {k : K} {v : Wall} (hk : IsPlace hD R r f sol φ cj k v) :
    v.refl = φ (gen hD (𝒯.old k)) := by
  obtain ⟨i, h, k₀, w₀, he, hw₀, hval⟩ := hk
  have hρ : sol.ρ i ⟨(keptPlane R _ k₀).refl, hw₀.refl_mem⟩ =
      (cj i)⁻¹ * φ (gen hD (𝒯.old k₀.1)) * cj i := by
    rw [← 𝒯.keptToParent_gen hD _ k₀, hconj]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    exact congrArg (sol.ρ i) (Subtype.ext (𝒯.keptHom_gen R _ k₀).symm)
  rw [← he, 𝒯.old_smul, ← incl_mul_gen_mul_inv hD, map_mul, map_mul, map_inv,
    ← Wall.conj_refl (g := φ (incl hD h) * cj i) (fun p => hval p), hw₀.refl_eq, hρ]
  group

variable {w : K → Wall} (hw : ∀ k, IsPlace hD R r f sol φ cj k (w k))
include hw

/-- The planes move with the group. -/
theorem value_smul_of_isPlace (hv : (r.gluingData R (r.discs R) f).IsValid) (g : G) (k : K)
    (p : UpperHalfSpace) : (w (g • k)).value (φ (incl hD g) p) = (w k).value p := by
  obtain ⟨i, h, k₀, w₀, he, hw₀, hval⟩ := hw k
  obtain ⟨w₁, hw₁, hval₁⟩ := (hw (g • k)).exists_at hD R hconj (h := g * h) k₀
    (by rw [mul_smul, he])
  obtain ⟨q, rfl⟩ := (φ (incl hD h) * cj i).surjective p
  rw [IsometryEquiv.mul_apply, hval, hw₀.eq hv hw₁, ← hval₁, map_mul, map_mul,
    IsometryEquiv.mul_apply]

/-- Halves at one vertex of faces that are not adjacent have disjoint caps. -/
theorem disjoint_cap_of_isPlace (hv : (r.gluingData R (r.discs R) f).IsValid) {k k' : K}
    (hkv : 𝒯.kv k = 𝒯.kv k') (hne : k ≠ k') (hadj : ¬ 𝒯.D'.Adj (.inl k) (.inl k')) :
    Disjoint (w k).cap (w k').cap := by
  have hcomm : ∀ (h : G) {a b : K}, 𝒯.D'.Adj (.inl a) (.inl b) →
      𝒯.D'.Adj (.inl (h • a)) (.inl (h • b)) := fun h {a b} hab => 𝒯.adj'_smul h hab
  obtain ⟨i, h, k₀, w₀, he, hw₀, hval⟩ := hw k
  have hk' : 𝒯.kv (h⁻¹ • k') = r.vert i := by
    rw [𝒯.kv_smul, ← hkv, ← he, 𝒯.kv_smul, inv_smul_smul, k₀.2]
  obtain ⟨w₁, hw₁, hval₁⟩ :=
    (hw k').exists_at hD R hconj (i := i) (h := h) ⟨h⁻¹ • k', hk'⟩ (smul_inv_smul h k')
  have hne₀ : k₀ ≠ ⟨h⁻¹ • k', hk'⟩ := fun e => hne (by
    rw [← he, e]
    exact smul_inv_smul h k')
  have hadj₀ : ¬ 𝒯.D'.Adj (.inl k₀.1) (.inl (h⁻¹ • k')) := fun e => hadj (by
    have := hcomm h e
    rwa [he, smul_inv_smul] at this)
  have hinner : 1 ≤ |w₀.inner w₁| := by
    have := sol.discrete i
    refine Wall.one_le_abs_inner (Γ := (sol.ρ i).range) ?_ ?_
    · rw [hw₀.refl_eq, hw₁.refl_eq, ← map_mul]
      exact ⟨_, rfl⟩
    rw [hw₀.refl_eq, hw₁.refl_eq, ← map_mul,
      (sol.ρ_injective hv i).isOfFinOrder_iff (f := sol.ρ i)]
    intro hfin
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    refine not_isOfFinOrder_refl_keptPlane hD R (r.vert i) hne₀ hadj₀
      (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩)
    have := congrArg Subtype.val e
    simpa only [Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_one] using this
  rw [Wall.cap_eq_image_of_value_apply_eq (g := φ (incl hD h) * cj i) hval,
    Wall.cap_eq_image_of_value_apply_eq (g := φ (incl hD h) * cj i) hval₁]
  exact disjoint_image_of_injective (sphereHomeomorph _).injective
    (hw₀.disjoint_cap hv hw₁ (disjoint_cap_keptPlane R _ hne₀ hadj₀) hinner)

/-- The cap of a half is beyond the edges that its face does not cross. -/
theorem cap_subset_of_isPlace (hv : (r.gluingData R (r.discs R) f).IsValid)
    {Δ : V → V → Set (OnePoint ℂ)}
    (hΔ : ∀ j (h : G), Δ (h • (r.edge j).1) (h • (r.edge j).2) =
      sphereMap (φ (incl hD h) * cj (r.piece j)) '' (sol.ψ (r.piece j) '' r.discs R j))
    (hΔc : ∀ x y, 𝒯.T.Adj x y → Δ y x = (closure (Δ x y))ᶜ) {k : K} {y : V}
    (hy : 𝒯.T.Adj (𝒯.kv k) y) (hnot : 𝒯.old k ∉ 𝒯.parentFaces y) :
    (w k).cap ⊆ Δ y (𝒯.kv k) := by
  obtain ⟨j, g, hg⟩ := r.exists_edge _ _ hy
  have hfst : g • (r.edge j).1 = 𝒯.kv k := congrArg Prod.fst hg
  have hsnd : g • (r.edge j).2 = y := congrArg Prod.snd hg
  have hk₀ : 𝒯.kv (g⁻¹ • k) = r.vert (r.piece j) := by
    rw [𝒯.kv_smul, ← hfst, inv_smul_smul, r.edge_fst]
  set k₀ : 𝒯.Kept (r.vert (r.piece j)) := ⟨g⁻¹ • k, hk₀⟩
  obtain ⟨w₀, hw₀, hval⟩ := (hw k).exists_at hD R hconj k₀ (smul_inv_smul g k)
  have hnot₀ : 𝒯.old k₀.1 ∉ 𝒯.parentFaces (r.edge j).2 := fun hm => hnot (by
    have := 𝒯.smul_mem_parentFaces g hm
    rwa [hsnd, ← 𝒯.old_smul, smul_inv_smul] at this)
  have hU : r.discs R j ∈ (r.gluingData R (r.discs R) f).translates (r.piece j) :=
    ⟨j, rfl, 1, one_mem _, by
      show sphereMap 1 '' r.discs R j = _
      rw [show sphereMap 1 = id from funext sphereMap_one, image_id]⟩
  have hsub : r.discs R j ⊆ (keptPlane R _ k₀).neg.cap := by
    set u := keptPlane R _ k₀
    have hJ : IsJordanDisc (r.discs R j) := hv.isJordanDisc j
    have havoid : ∀ z ∈ r.discs R j, u.idealValue z ≠ 0 := fun z hz hz0 => by
      obtain ⟨-, hst⟩ := hv.precise j j rfl u.refl (refl_keptPlane_mem R _ k₀)
        ⟨z, ⟨z, hz, u.sphereMap_refl_eq_self_iff.2 hz0⟩, hz⟩
      have hfix := (r.treeHom_eq_iff_image_discs hD R j j
        (gen (𝒯.isInvariant_keptGraph _) k₀) rfl).2 (by
          rw [𝒯.keptHom_gen]
          exact hst.2)
      rw [keptToParent_gen] at hfix
      have hedge : gen hD (𝒯.old k₀.1) ∈ 𝒯.edgeGroup hD (r.edge j) := by
        refine (𝒯.mem_edgeGroup_iff_treeHom hD).2 ⟨?_, hfix⟩
        rw [r.edge_fst, ← 𝒯.keptToParent_gen hD, ← 𝒯.mem_vertexGroup_iff_treeHom hD,
          ← 𝒯.range_keptToParent hD]
        exact ⟨_, rfl⟩
      exact hnot₀ (mem_of_simple_mem_closure ((𝒯.mem_edgeGroup_iff hD).1 hedge).2.2)
    obtain ⟨a, hA⟩ := 𝒯.nonempty_edgeFaces (r.adj_vert j)
    obtain ⟨z, hz⟩ := ((R _).walls.wall a).nonempty_cap UpperHalfSpace.basePoint
    have hzU : z ∈ r.discs R j :=
      RightAngledWalls.tileDomain_subset_filledDomain
        (RightAngledWalls.caps_subset_tileDomain (mem_iUnion₂.2 ⟨a, hA, hz⟩))
    have hzu : z ∈ u.neg.cap := by
      show u.neg.idealValue z < 0
      rw [Wall.idealValue_neg, neg_lt_zero]
      refine not_le.1 fun hle => hnot₀ ?_
      obtain ⟨n, hn, hne⟩ := hA
      have hadj : 𝒯.D'.Adj a.1 (.inl k₀.1) := ((R _).inner_wall_eq_zero_iff a _).1
        ((R _).walls.inner_eq_zero_of_idealValue hz (fun e => by
          have := congrArg Subtype.val e
          rw [hn] at this
          exact Sum.inr_ne_inl this) hle)
      rw [hn] at hadj
      have hadj' : 𝒯.T.Adj (𝒯.kv k₀.1) (r.edge j).2 := by
        rw [hk₀]
        exact r.adj_vert j
      obtain ⟨k', hk', hkk⟩ := (𝒯.cross_iff k₀.1 (r.edge j).2 hadj').2
        ⟨n, hne.trans (Prod.ext hk₀.symm rfl), hadj.symm⟩
      exact ⟨k', hk', hkk⟩
    refine hJ.isConnected.isPreconnected.subset_left_of_subset_union u.neg.isOpen_cap
      u.isOpen_cap u.disjoint_cap_neg.symm (fun z hz => ?_) ⟨z, hzU, hzu⟩
    rcases u.mem_cap_or_idealValue_eq_zero z with h | h | h
    · exact Or.inr h
    · exact Or.inl h
    · exact absurd h (havoid z hz)
  rw [hΔc _ _ hy, ← hfst, ← hsnd, hΔ,
    Wall.cap_eq_image_of_value_apply_eq (g := φ (incl hD g) * cj (r.piece j)) hval,
    ← coe_sphereHomeomorph, ← Homeomorph.image_closure, ← Homeomorph.image_compl]
  exact image_mono (hw₀.cap_subset hU hsub)

/-- **The sign of three halves at one vertex.** -/
theorem tripleSign_of_isPlace (hv : (r.gluingData R (r.discs R) f).IsValid)
    (hcj : ∀ i, cj i ∈ orientationPreserving)
    (hor : ∀ g : G, φ (incl hD g) ∈ orientationPreserving)
    (hiso : ∀ i, ∃ Ψ : ℝ → (OnePoint ℂ ≃ₜ OnePoint ℂ), (∀ x, Continuous fun t => Ψ t x) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ x, Ψ 1 x = sol.ψ i x) ∧
      ∀ t (g : (r.gluingData R (r.discs R) f).G i),
        (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving → ∃ A : SL(2, ℂ),
          ∀ x, Ψ t (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) =
            moebiusAtInfinity A (Ψ t x))
    {k l m : K} (hkl : 𝒯.D'.Adj (.inl k) (.inl l)) (hlm : 𝒯.D'.Adj (.inl l) (.inl m))
    (hmk : 𝒯.D'.Adj (.inl m) (.inl k)) :
    tripleSign (w k) (w l) (w m) = σ (𝒯.old k) (𝒯.old l) (𝒯.old m) := by
  have hcomm : ∀ (h : G) {a b : K}, 𝒯.D'.Adj (.inl a) (.inl b) →
      𝒯.D'.Adj (.inl (h • a)) (.inl (h • b)) := fun h {a b} hab => 𝒯.adj'_smul h hab
  have hl : 𝒯.kv l = 𝒯.kv k := (𝒯.adj'_vertex hkl).symm
  have hm : 𝒯.kv m = 𝒯.kv k := 𝒯.adj'_vertex hmk
  obtain ⟨i, h, k₀, w₀, he, hw₀, hval⟩ := hw k
  have hv₀ : ∀ {a : K}, 𝒯.kv a = 𝒯.kv k → 𝒯.kv (h⁻¹ • a) = r.vert i := fun {a} ha => by
    rw [𝒯.kv_smul, ha, ← he, 𝒯.kv_smul, inv_smul_smul, k₀.2]
  obtain ⟨w₁, hw₁, hval₁⟩ :=
    (hw l).exists_at hD R hconj (i := i) (h := h) ⟨h⁻¹ • l, hv₀ hl⟩ (smul_inv_smul h l)
  obtain ⟨w₂, hw₂, hval₂⟩ :=
    (hw m).exists_at hD R hconj (i := i) (h := h) ⟨h⁻¹ • m, hv₀ hm⟩ (smul_inv_smul h m)
  have hk₀ : k₀.1 = h⁻¹ • k := by rw [← he, inv_smul_smul]
  have a₁ : 𝒯.D'.Adj (.inl k₀.1) (.inl (h⁻¹ • l)) := hk₀ ▸ hcomm h⁻¹ hkl
  have a₂ : 𝒯.D'.Adj (.inl (h⁻¹ • l)) (.inl (h⁻¹ • m)) := hcomm h⁻¹ hlm
  have a₃ : 𝒯.D'.Adj (.inl (h⁻¹ • m)) (.inl k₀.1) := hk₀ ▸ hcomm h⁻¹ hmk
  have o₁ : (keptPlane R _ k₀).inner (keptPlane R _ ⟨h⁻¹ • l, hv₀ hl⟩) = 0 :=
    (R _).inner_eq_zero _ _ a₁
  have o₂ : (keptPlane R _ ⟨h⁻¹ • l, hv₀ hl⟩).inner (keptPlane R _ ⟨h⁻¹ • m, hv₀ hm⟩) = 0 :=
    (R _).inner_eq_zero _ _ a₂
  have o₃ : (keptPlane R _ ⟨h⁻¹ • m, hv₀ hm⟩).inner (keptPlane R _ k₀) = 0 :=
    (R _).inner_eq_zero _ _ a₃
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨc⟩ := hiso i
  rw [tripleSign_transport (g := φ (incl hD h) * cj i) (mul_mem (hor h) (hcj i))
      (fun p => hval p) (fun p => hval₁ p) (fun p => hval₂ p) (hw₀.inner_eq_zero hv hw₁ o₁)
      (hw₁.inner_eq_zero hv hw₂ o₂) (hw₂.inner_eq_zero hv hw₀ o₃),
    hw₀.tripleSign_eq hv hw₁ hw₂ o₁ o₂ o₃ Ψ hΨ hΨ0 hΨ1 hΨc]
  refine ((R _).tripleSign_eq (𝒯.keptFace _ k₀) (𝒯.keptFace _ ⟨h⁻¹ • l, hv₀ hl⟩)
    (𝒯.keptFace _ ⟨h⁻¹ • m, hv₀ hm⟩) a₁ a₂ a₃).trans
    (Eq.trans ?_ (𝒯.sign_old hkl hlm hmk))
  show 𝒯.sign (.inl k₀.1) (.inl (h⁻¹ • l)) (.inl (h⁻¹ • m)) = _
  rw [hk₀]
  exact 𝒯.sign_smul h⁻¹ hkl hlm hmk

omit hconj hw in
include hD in
/-- A face crossing an edge has another crossing face not adjacent to it. -/
theorem exists_crossing_partner (hv : (r.gluingData R (r.discs R) f).IsValid) {k k' : K}
    (ho : 𝒯.old k = 𝒯.old k') (hadj : 𝒯.T.Adj (𝒯.kv k) (𝒯.kv k')) :
    ∃ v, v ∈ 𝒯.parentFaces (𝒯.kv k) ∧ v ∈ 𝒯.parentFaces (𝒯.kv k') ∧ v ≠ 𝒯.old k ∧
      ¬ D.Adj (𝒯.old k) v := by
  obtain ⟨j, g, hg⟩ := r.exists_edge _ _ hadj
  have hfst : g • (r.edge j).1 = 𝒯.kv k := congrArg Prod.fst hg
  have hsnd : g • (r.edge j).2 = 𝒯.kv k' := congrArg Prod.snd hg
  have hback : ∀ {a : K} {x : V}, g • x = 𝒯.kv a → 𝒯.old a = 𝒯.old k →
      g⁻¹ • 𝒯.old k ∈ 𝒯.parentFaces x := fun {a x} hx ha => by
    refine ⟨g⁻¹ • a, ?_, ?_⟩
    · rw [𝒯.kv_smul, ← hx, inv_smul_smul]
    · rw [𝒯.old_smul, ha]
  obtain ⟨v, h₁, h₂, hne, hna⟩ := r.exists_partner hD R (r.discs R) f
    (fun j k z hk => r.treeHom_eq_iff_image_discs hD R j k z hk) hv j
    (u := g⁻¹ • 𝒯.old k) (hback hfst rfl) (hback hsnd ho.symm)
  refine ⟨g • v, hfst ▸ 𝒯.smul_mem_parentFaces g h₁, hsnd ▸ 𝒯.smul_mem_parentFaces g h₂,
    fun e => hne (by rw [← e, inv_smul_smul]), fun e => hna ?_⟩
  have := hD g⁻¹ e
  rwa [inv_smul_smul] at this

omit hw in
/-- **The planes of the halves**, and the sign of three of them at one vertex. -/
theorem exists_isHalfPlaces (hv : (r.gluingData R (r.discs R) f).IsValid)
    (hcj : ∀ i, cj i ∈ orientationPreserving)
    (hor : ∀ g : G, φ (incl hD g) ∈ orientationPreserving) {Δ : V → V → Set (OnePoint ℂ)}
    (hΔ : ∀ j (h : G), Δ (h • (r.edge j).1) (h • (r.edge j).2) =
      sphereMap (φ (incl hD h) * cj (r.piece j)) '' (sol.ψ (r.piece j) '' r.discs R j))
    (hΔc : ∀ x y, 𝒯.T.Adj x y → Δ y x = (closure (Δ x y))ᶜ)
    (hiso : ∀ i, ∃ Ψ : ℝ → (OnePoint ℂ ≃ₜ OnePoint ℂ), (∀ x, Continuous fun t => Ψ t x) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ x, Ψ 1 x = sol.ψ i x) ∧
      ∀ t (g : (r.gluingData R (r.discs R) f).G i),
        (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving → ∃ A : SL(2, ℂ),
          ∀ x, Ψ t (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) =
            moebiusAtInfinity A (Ψ t x)) :
    ∃ w : K → Wall, 𝒯.IsHalfPlaces hD φ Δ w ∧
      ∀ {k l m}, 𝒯.D'.Adj (.inl k) (.inl l) → 𝒯.D'.Adj (.inl l) (.inl m) →
        𝒯.D'.Adj (.inl m) (.inl k) →
        tripleSign (w k) (w l) (w m) = σ (𝒯.old k) (𝒯.old l) (𝒯.old m) := by
  choose w hw using exists_isPlace (sol := sol) (φ := φ) (cj := cj) hD R hv
  exact ⟨w,
    { refl_eq := fun k => (hw k).refl_eq hD R hconj
      value_smul := value_smul_of_isPlace hD R hconj hw hv
      disjoint_cap := fun _ _ => disjoint_cap_of_isPlace hD R hconj hw hv
      cap_subset := fun _ _ => cap_subset_of_isPlace hD R hconj hw hv hΔ hΔc
      exists_partner := fun _ _ => exists_crossing_partner hD R hv },
    tripleSign_of_isPlace hD R hconj hw hv hcj hor hiso⟩

end Representatives

end Manifold3.Pattern.TreeOfPieces

end
