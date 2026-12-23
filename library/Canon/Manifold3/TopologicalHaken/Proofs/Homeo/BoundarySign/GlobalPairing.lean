/-
The pairing of transports of a piece, component by component.
-/
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.SurfaceSymmetry
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.SignSearch
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.ClassDegree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Signs

/-!
# The pairing on the components against transports of the whole piece

The pairing of two transports of the sides is a sum over the components, and a homeomorphism
multiplies the part of a component by one sign.  Transports of the whole piece pair to zero: so
their parts cancel when there are two components, and vanish when there is one.

## Main definitions

* `LowDimensionalTopology.PieceInput.classPairing`: the part of one component.
* `LowDimensionalTopology.PieceInput.sideInclusion`: the sides in the space.

## Main results

* `LowDimensionalTopology.BoundarySign.hasSign_of_forall_classPairing`, `exists_classDegree`.
* `LowDimensionalTopology.BoundarySign.classPairing_eq_zero_of_forall`, `classPairing_add_eq_zero`.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open Manifold3 (tetrahedraSpace)
open NormalSurfaces (tetraList)
open NormalSurfaces.Conjugacy (mem_tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology

namespace PieceInput

variable (x : PieceInput)

/-- The part of the component of a label in the pairing of two transports. -/
def classPairing (v : ℕ)
    (σ τ : PathTransport (tetrahedraSpace x.sides) (Multiplicative ℤ)) : ℤ :=
  ∑ u ∈ (classList x.1.1 (sideList x.1) v).toFinset,
    faceCoeff (signedFaces (tetraList x.1) x.2.1) u * cupValue (x.edgeValue σ) (x.edgeValue τ) u

/-- The sides in the space. -/
def sideInclusion : C(tetrahedraSpace x.sides, x.space) :=
  ⟨Set.inclusion (tetrahedraSpace_subset (L := sideList x.1) fun _ hm =>
    exists_superset_of_mem_sideList hm), continuous_inclusion _⟩

end PieceInput

namespace BoundarySign

/-- The values of a transport on the three steps of a member multiply. -/
theorem toFun_stepPath_mul {c : ℕ × List (List ℕ)} {G : Type} [Group G]
    (σ : PathTransport (tetrahedraSpace c) G) {a b e : ℕ} (hab : SameMember c a b)
    (hbe : SameMember c b e) (hae : SameMember c a e)
    (h : ∃ m ∈ c.2, a ∈ m ∧ b ∈ m ∧ e ∈ m) :
    σ.toFun (stepPath hab) * σ.toFun (stepPath hbe) = σ.toFun (stepPath hae) := by
  obtain ⟨m, hm, ha, hb, he⟩ := h
  rw [← σ.map_trans]
  refine σ.map_homotopic (homotopic_iff_labelTransport.2 ?_)
  rw [(labelTransport c).map_trans, labelTransport_stepPath, labelTransport_stepPath,
    labelTransport_stepPath]
  exact stepVal_mul hm ha hb he hab.1 hab.2.1 hae.2.1

variable {x y : PieceInput}

/-- **Transports of the whole piece pair to zero.** -/
theorem sidePairing_comap_eq_zero (hx : IsPiece x)
    (ρ ρ' : PathTransport x.space (Multiplicative ℤ)) :
    x.sidePairing (ρ.comap x.sideInclusion) (ρ'.comap x.sideInclusion) = 0 := by
  classical
  let val : PathTransport x.space (Multiplicative ℤ) → ℕ → ℕ → ℤ := fun ρ a b =>
    if h : SameMember x.1 a b then (ρ.toFun (stepPath h)).toAdd else 0
  have hface : ∀ q ∈ signedFaces (tetraList x.1) x.2.1, ∀ i j : Fin 3,
      ∃ k ∈ x.1.2, q.1.getD i 0 ∈ k ∧ q.1.getD j 0 ∈ k ∧ (∀ l : Fin 3, q.1.getD l 0 ∈ k) ∧
        SameMember x.1 (q.1.getD i 0) (q.1.getD j 0) := fun q hq i j => by
    obtain ⟨n, hn, p, hp⟩ := mem_signedFaces hq
    obtain ⟨k, hk, hmem, -, h4⟩ := exists_member_of_mem_tetraList hx.isTetrahedronList
      (List.getD_eq_getElem _ [] hn ▸ List.getElem_mem hn : (tetraList x.1).getD n [] ∈ _)
    have hk' : ∀ l : Fin 3, q.1.getD l 0 ∈ k := fun l => by
      refine (hmem _).1 ?_
      generalize (tetraList x.1).getD n [] = T₀ at hp h4
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, T₀ = [a, b, c, d] := by
        match T₀, h4 with
        | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
      rw [hp]
      fin_cases p <;> fin_cases l <;> simp [faceWithout]
    exact ⟨k, hk, hk' i, hk' j, hk', ((hx.isTetrahedronList k hk).2.2 _ (hk' i)).2,
      ((hx.isTetrahedronList k hk).2.2 _ (hk' j)).2, k, hk, hk' i, hk' j⟩
  have hcoc : ∀ ρ, ∀ q ∈ signedFaces (tetraList x.1) x.2.1, coboundary (val ρ) q.1 = 0 :=
    fun ρ q hq => by
      obtain ⟨k, hk, -, -, hall, h01⟩ := hface q hq 0 1
      obtain ⟨-, -, -, -, -, h12⟩ := hface q hq 1 2
      obtain ⟨-, -, -, -, -, h02⟩ := hface q hq 0 2
      have s₀₁ : SameMember x.1 (q.1.getD 0 0) (q.1.getD 1 0) := h01
      have s₁₂ : SameMember x.1 (q.1.getD 1 0) (q.1.getD 2 0) := h12
      have s₀₂ : SameMember x.1 (q.1.getD 0 0) (q.1.getD 2 0) := h02
      simp only [coboundary, val, dif_pos s₀₁, dif_pos s₁₂, dif_pos s₀₂]
      rw [← toFun_stepPath_mul ρ s₀₁ s₁₂ s₀₂ ⟨k, hk, hall 0, hall 1, hall 2⟩, toAdd_mul]
      ring
  have hval : ∀ (ρ : PathTransport x.space (Multiplicative ℤ)) (u : List ℕ),
      u ∈ sideList x.1 → ∀ i j : Fin 3,
        x.edgeValue (ρ.comap x.sideInclusion) (u.getD i 0) (u.getD j 0) =
          val ρ (u.getD i 0) (u.getD j 0) := fun ρ u hu i j => by
    obtain ⟨-, h3, hle⟩ := hx.isSignedSurface.sorted u hu
    have hs : SameMember x.sides (u.getD i 0) (u.getD j 0) :=
      ⟨hle _ (getD_mem h3 i), hle _ (getD_mem h3 j), u, hu, getD_mem h3 i, getD_mem h3 j⟩
    obtain ⟨M, hM, hsub⟩ := exists_superset_of_mem_sideList hu
    have hc : SameMember x.1 (u.getD i 0) (u.getD j 0) :=
      ⟨hs.1, hs.2.1, M, hM, hsub (getD_mem h3 i), hsub (getD_mem h3 j)⟩
    rw [PieceInput.edgeValue, dif_pos hs]
    simp only [val, dif_pos hc]
    exact congrArg Multiplicative.toAdd (toFun_congr ρ _ _ fun _ => rfl)
  refine Eq.trans ?_ (pairing_eq_zero_of_cocycle hx.isSignedSurface.bounds (hcoc ρ) (hcoc ρ'))
  rw [PieceInput.sidePairing, pairing_eq_sum hx.isSignedSurface.bounds,
    pairing_eq_sum hx.isSignedSurface.bounds]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [List.mem_toFinset] at hu
  simp only [cupValue]
  rw [show (x.edgeValue (ρ.comap x.sideInclusion) (u.getD 0 0) (u.getD 1 0)) =
      val ρ (u.getD 0 0) (u.getD 1 0) from hval ρ u hu 0 1,
    show (x.edgeValue (ρ'.comap x.sideInclusion) (u.getD 1 0) (u.getD 2 0)) =
      val ρ' (u.getD 1 0) (u.getD 2 0) from hval ρ' u hu 1 2]

/-- The first label of a side. -/
theorem sameMember_getD (hx : IsPiece x) {u : List ℕ} (hu : u ∈ sideList x.1) :
    SameMember x.sides (u.getD 0 0) (u.getD 0 0) := by
  obtain ⟨-, h3, hle⟩ := hx.isSignedSurface.sorted u hu
  have m₀ : u.getD 0 0 ∈ u := getD_mem h3 0
  exact ⟨hle _ m₀, hle _ m₀, u, hu, m₀, m₀⟩

/-- A side belongs to the component of a label exactly when its first label is joined to it. -/
theorem mem_classList_iff_joined (hx : IsPiece x) {v : ℕ} (hv : SameMember x.sides v v)
    {u : List ℕ} (hu : u ∈ sideList x.1) :
    u ∈ classList x.1.1 (sideList x.1) v ↔
      Joined (labelVertex hv) (labelVertex (sameMember_getD hx hu)) := by
  have m₀ : u.getD 0 0 ∈ u := getD_mem (hx.isSignedSurface.sorted u hu).2.1 0
  rw [joined_iff_exists_walk]
  exact ⟨fun h => exists_walk_of_mem hx.isSignedSurface h m₀,
    fun h => mem_classList.2 ⟨hu, _, m₀, h⟩⟩

/-- **With one component the part of transports of the piece vanishes.** -/
theorem classPairing_eq_zero_of_forall (hx : IsPiece x) {v : ℕ} (hv : SameMember x.sides v v)
    (hall : ∀ p, Joined (labelVertex hv) p) (ρ ρ' : PathTransport x.space (Multiplicative ℤ)) :
    x.classPairing v (ρ.comap x.sideInclusion) (ρ'.comap x.sideInclusion) = 0 := by
  refine Eq.trans ?_ (sidePairing_comap_eq_zero hx ρ ρ')
  rw [PieceInput.classPairing, PieceInput.sidePairing, pairing_eq_sum hx.isSignedSurface.bounds]
  refine Finset.sum_congr (Finset.ext fun u => ?_) fun _ _ => rfl
  rw [List.mem_toFinset, List.mem_toFinset]
  exact ⟨fun h => (mem_classList.1 h).1, fun h => (mem_classList_iff_joined hx hv h).2 (hall _)⟩

/-- **With two components the parts of transports of the piece cancel.** -/
theorem classPairing_add_eq_zero (hx : IsPiece x) {v w : ℕ} (hv : SameMember x.sides v v)
    (hw : SameMember x.sides w w) (hvw : ¬ Joined (labelVertex hv) (labelVertex hw))
    (hall : ∀ p, Joined (labelVertex hv) p ∨ Joined (labelVertex hw) p)
    (ρ ρ' : PathTransport x.space (Multiplicative ℤ)) :
    x.classPairing v (ρ.comap x.sideInclusion) (ρ'.comap x.sideInclusion) +
      x.classPairing w (ρ.comap x.sideInclusion) (ρ'.comap x.sideInclusion) = 0 := by
  classical
  refine Eq.trans ?_ (sidePairing_comap_eq_zero hx ρ ρ')
  rw [PieceInput.classPairing, PieceInput.classPairing, PieceInput.sidePairing,
    pairing_eq_sum hx.isSignedSurface.bounds, ← Finset.sum_union]
  · refine Finset.sum_congr (Finset.ext fun u => ?_) fun _ _ => rfl
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, List.mem_toFinset]
    refine ⟨fun h => h.elim (fun h => (mem_classList.1 h).1) fun h => (mem_classList.1 h).1,
      fun h => (hall _).imp (mem_classList_iff_joined hx hv h).2
        (mem_classList_iff_joined hx hw h).2⟩
  · refine Finset.disjoint_left.2 fun u huv huw => hvw ?_
    rw [List.mem_toFinset] at huv huw
    exact ((mem_classList_iff_joined hx hv (mem_classList.1 huv).1).1 huv).trans
      ((mem_classList_iff_joined hx hw (mem_classList.1 huw).1).1 huw).symm

/-- The part of a component is the pairing of the homomorphisms on its loops. -/
theorem classPairing_eq_cupPairing (hx : IsPiece x) {v : ℕ} (hv : SameMember x.sides v v)
    {x₀ : classSpace x.1.1 (sideList x.1) v} (q : ∀ a, Path x₀ a)
    (σ τ : PathTransport (tetrahedraSpace x.sides) (Multiplicative ℤ)) :
    x.classPairing v σ τ = cupPairing (tetraList x.1) x.2.1 (sideList x.1) (classLabel q)
      (loopValueHom (σ.comap (classInclusion x.1.1 (sideList x.1) v)) x₀)
      (loopValueHom (τ.comap (classInclusion x.1.1 (sideList x.1) v)) x₀) :=
  sum_classList_eq_cupPairing hx.isSignedSurface hv q σ τ _ _
    (fun a b h => by rw [PieceInput.edgeValue, dif_pos h])
    fun a b h => by rw [PieceInput.edgeValue, dif_pos h]

/-- A homomorphism of the loops of a component is that of a transport of the sides. -/
theorem exists_transport_loopValueHom (hx : IsPiece x) {v : ℕ} (hv : SameMember x.sides v v)
    (x₀ : classSpace x.1.1 (sideList x.1) v)
    (c : FundamentalGroup (classSpace x.1.1 (sideList x.1) v) x₀ →* Multiplicative ℤ) :
    ∃ σ : PathTransport (tetrahedraSpace x.sides) (Multiplicative ℤ),
      loopValueHom (σ.comap (classInclusion x.1.1 (sideList x.1) v)) x₀ = c := by
  obtain ⟨r, hr, -⟩ := exists_classRetraction hx.isSignedSurface hv x₀
  obtain ⟨hpc, -⟩ := exists_isOrientation_classChain hx.isSignedSurface hv
  let q : ∀ a, Path x₀ a := fun a => PathConnectedSpace.somePath x₀ a
  refine ⟨((closedUpTransport q).map c).comap r, ?_⟩
  exact (loopValueHom_eq (σ := (closedUpTransport q).map c) fun γ =>
    toFun_congr ((closedUpTransport q).map c)
      ((γ.map (classInclusion _ _ _).continuous).map r.continuous) γ fun t => hr (γ t)).trans
    (loopValueHom_map_closedUpTransport q c)

/-- **A transport with values on the loops of a component has a partner.** -/
theorem exists_classPairing_ne_zero (hx : IsPiece x) {v : ℕ} (hv : SameMember x.sides v v)
    {x₀ : classSpace x.1.1 (sideList x.1) v}
    {σ : PathTransport (tetrahedraSpace x.sides) (Multiplicative ℤ)}
    (hσ : loopValueHom (σ.comap (classInclusion x.1.1 (sideList x.1) v)) x₀ ≠ 1) :
    ∃ τ, x.classPairing v σ τ ≠ 0 := by
  obtain ⟨hpc, -⟩ := exists_isOrientation_classChain hx.isSignedSurface hv
  let q : ∀ a, Path x₀ a := fun a => PathConnectedSpace.somePath x₀ a
  obtain ⟨e, he⟩ := exists_cupPairing_classLabel_ne_zero q hx.isSignedSurface hv hσ
  obtain ⟨τ, hτ⟩ := exists_transport_loopValueHom hx hv x₀ e
  exact ⟨τ, by rwa [classPairing_eq_cupPairing hx hv q, hτ]⟩

/-- The homomorphism of a pulled back transport. -/
theorem loopValueHom_comap_comap {v v' : ℕ}
    (g : C(tetrahedraSpace x.sides, tetrahedraSpace y.sides))
    (k : C(classSpace x.1.1 (sideList x.1) v, classSpace y.1.1 (sideList y.1) v'))
    (hk : ∀ p, classInclusion y.1.1 (sideList y.1) v' (k p) =
      g (classInclusion x.1.1 (sideList x.1) v p))
    (σ : PathTransport (tetrahedraSpace y.sides) (Multiplicative ℤ))
    (x₀ : classSpace x.1.1 (sideList x.1) v) :
    loopValueHom ((σ.comap g).comap (classInclusion x.1.1 (sideList x.1) v)) x₀ =
      (loopValueHom (σ.comap (classInclusion y.1.1 (sideList y.1) v')) (k x₀)).comp
        (FundamentalGroup.map k x₀) := MonoidHom.ext fun p => by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  refine (loopValueHom_mk _ γ).trans (Eq.trans ?_ (loopValueHom_mk
    (σ.comap (classInclusion y.1.1 (sideList y.1) v')) (γ.map k.continuous)).symm)
  exact congrArg (·⁻¹) (toFun_congr σ _ _ fun t => (hk _).symm)

variable (hx : IsPiece x) (hy : IsPiece y) (h : x.space ≃ₜ y.space)

include hx hy in
/-- **A homeomorphism multiplies the part of a component by a sign.** -/
theorem exists_classDegree {v v' : ℕ} (hv : SameMember x.sides v v)
    (hv' : SameMember y.sides v' v')
    (hj : Joined (labelVertex hv') (hx.sideMap hy h (labelVertex hv))) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ σ τ,
      x.classPairing v (σ.comap (hx.sideMap hy h : C(_, _)))
          (τ.comap (hx.sideMap hy h : C(_, _))) = d * y.classPairing v' σ τ := by
  obtain ⟨k, hk⟩ := exists_classHomeomorph hx.isSignedSurface hy.isSignedSurface
    (hx.sideMap hy h) hv hv' hj
  obtain ⟨d, hd, -, -, hpair⟩ :=
    exists_degree_cupPairing hx.isSignedSurface hv hy.isSignedSurface hv' k
  obtain ⟨hpc, -⟩ := exists_isOrientation_classChain hx.isSignedSurface hv
  obtain ⟨hpc', -⟩ := exists_isOrientation_classChain hy.isSignedSurface hv'
  let x₀ : classSpace x.1.1 (sideList x.1) v :=
    labelVertex (sameMember_classList hv ⟨[v], isWalk_singleton.2 ⟨rfl, rfl, hv⟩⟩)
  let q : ∀ a, Path x₀ a := fun a => PathConnectedSpace.somePath x₀ a
  let q' : ∀ a, Path (k x₀) a := fun a => PathConnectedSpace.somePath (k x₀) a
  refine ⟨d, hd, fun σ τ => ?_⟩
  let kC : C(classSpace x.1.1 (sideList x.1) v, classSpace y.1.1 (sideList y.1) v') := k
  let gC : C(tetrahedraSpace x.sides, tetrahedraSpace y.sides) := hx.sideMap hy h
  rw [classPairing_eq_cupPairing hx hv q, classPairing_eq_cupPairing hy hv' q',
    loopValueHom_comap_comap gC kC hk, loopValueHom_comap_comap gC kC hk]
  exact hpair x₀ q q' _ _

include hx hy in
/-- **The sign from the parts of the components.** -/
theorem hasSign_of_forall_classPairing {e : Bool}
    (H : ∀ (v v' : ℕ) (hv : SameMember x.sides v v) (hv' : SameMember y.sides v' v'),
      Joined (labelVertex hv') (hx.sideMap hy h (labelVertex hv)) → ∀ σ τ,
        x.classPairing v (σ.comap (hx.sideMap hy h : C(_, _)))
            (τ.comap (hx.sideMap hy h : C(_, _))) = signOf e * y.classPairing v' σ τ) :
    HasSign x y h e := by
  refine (hasSign_iff_forall_class hx.isSignedSurface hy.isSignedSurface h (hx.sideMap hy h)
    (hx.coe_sideMap hy h) e).2 fun v v' hv hv' k hk x₀ q q' c c' => ?_
  obtain ⟨σ, rfl⟩ := exists_transport_loopValueHom hy hv' (k x₀) c
  obtain ⟨τ, rfl⟩ := exists_transport_loopValueHom hy hv' (k x₀) c'
  have hj : Joined (labelVertex hv') (hx.sideMap hy h (labelVertex hv)) := by
    have h1 := (mem_classSpace_iff hy.isSignedSurface hv'
      (classInclusion _ _ _ (k (labelVertex (sameMember_classList hv
        ⟨[v], isWalk_singleton.2 ⟨rfl, rfl, hv⟩⟩))))).1 (k _).2
    rwa [hk] at h1
  let kC : C(classSpace x.1.1 (sideList x.1) v, classSpace y.1.1 (sideList y.1) v') := k
  let gC : C(tetrahedraSpace x.sides, tetrahedraSpace y.sides) := hx.sideMap hy h
  refine Eq.trans ?_ ((H v v' hv hv' hj σ τ).trans
    (congrArg (signOf e * ·) (classPairing_eq_cupPairing hy hv' q' σ τ)))
  rw [classPairing_eq_cupPairing hx hv q]
  exact congrArg₂ (cupPairing _ _ _ _) (loopValueHom_comap_comap gC kC hk σ x₀).symm
    (loopValueHom_comap_comap gC kC hk τ x₀).symm

end BoundarySign

end LowDimensionalTopology

end
