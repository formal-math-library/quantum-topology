/-
Manifolds with a torus between two small pieces have groups of Sol type.
-/
import Canon.Bridge.Proofs.Manifold3.TorsionFree.Irreducible
import Canon.Bridge.Proofs.TorusTheorem.Fibre.VirtuallyBoundary
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Recognition
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.NormalSlope
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SolSides
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Line

/-!
# Recognition of groups of Sol type

Let a torus of a minimal decomposition of a closed manifold have pieces that are virtually
boundary on both sides.  The tree of the decomposition is a line, so the group is an extension of
the integers or of the infinite dihedral group by the group of the torus.  No class of the torus
spans a normal subgroup, as it would be a slope of fibrations on both sides.  So the group has a
code of Sol type, or it is an extension of the integers by the lattice through a matrix of
determinant one and trace at most one in absolute value.

## Main results

* `LowDimensionalTopology.Chambers.exists_lattice`
* `LowDimensionalTopology.Chambers.false_of_normal_slope`
* `LowDimensionalTopology.Chambers.exists_solCode_or_elliptic`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology Multiplicative
open scoped Manifold ContDiff unitInterval Matrix
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut manifoldBoundary curveClass)
open FundamentalGroup (fundamentalGroupMulEquivOfPath mapOfEq)
open NormalSurfaces.TorusUniqueness NormalSurfaces.SeifertClass
open LowDimensionalTopology.Sol

namespace LowDimensionalTopology.Chambers

/-- A class that spans a normal subgroup moves along two paths to itself or its inverse. -/
theorem mulEquivOfPath_eq_or_inv {X : Type*} [TopologicalSpace X] {x₀ z : X}
    {a : FundamentalGroup X x₀} (hn : ∀ g, g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a⁻¹)
    (P Q : Path x₀ z) :
    fundamentalGroupMulEquivOfPath P a = fundamentalGroupMulEquivOfPath Q a ∨
      fundamentalGroupMulEquivOfPath P a = (fundamentalGroupMulEquivOfPath Q a)⁻¹ := by
  have hP : fundamentalGroupMulEquivOfPath P a =
      fundamentalGroupMulEquivOfPath Q (fundamentalGroupMulEquivOfPath (P.trans Q.symm) a) := by
    rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_congr
        (p := (P.trans Q.symm).trans Q) (q := P) (Path.Homotopic.Quotient.eq.1 (by
          simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
            Path.Homotopic.Quotient.trans_assoc]))]
  rw [hP, FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply]
  exact (hn _).imp (congrArg _) fun e => (congrArg _ e).trans (map_inv _ _)

/-- A power of the class of a loop based at another name of its first point. -/
theorem mulEquivOfPath_cast_eq_curveClass {Y : Type*} [TopologicalSpace Y] {x y : Y}
    {k : C(Circle, Y)} (e : k 1 = y) {l : Path x y} {a : FundamentalGroup Y x} {n : ℤ}
    (h : fundamentalGroupMulEquivOfPath l a = mapOfEq k e (Circle.positiveGenerator 1) ^ n) :
    fundamentalGroupMulEquivOfPath (l.cast rfl e) a = curveClass k ^ n := by
  subst e
  simpa [curveClass_eq_mapOfEq] using h

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
  (hirr : Manifold3.IsIrreducible M) (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
  (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) {C : TwoSidedCut M}
  (hC : C.surface = ⋃₀ 𝒯) {x₀ : M} [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
include hM hirr hbdM h hne hC hloc

/-- **The elements that fix an edge form a lattice.** -/
theorem exists_lattice {y : C.surface} (γ : Path x₀ (y : M)) :
    ∃ ι : Multiplicative Vec →* FundamentalGroup M x₀, Injective ι ∧
      ∀ g, (g • C.minus (Piece.of y.2 (qmk γ)) = C.minus (Piece.of y.2 (qmk γ)) ∧
        g • C.plus (Piece.of y.2 (qmk γ)) = C.plus (Piece.of y.2 (qmk γ))) ↔
          ∃ v : Vec, ι (ofAdd v) = g := by
  set d := Piece.of y.2 (qmk γ)
  obtain ⟨x, hx, δ, hv⟩ := exists_rep (x₀ := x₀) (C.minus d)
  obtain ⟨hX, -, -, hbd, hinj⟩ := piece_facts hM hirr hbdM h hne hC hx
  obtain ⟨f, -, hf, hsurj, hfsmul⟩ := exists_planes hx hloc hbd hinj δ
  obtain ⟨w, hw⟩ := hsurj (C.plus d) (by rw [← hv]; exact C.adj_ends hloc d)
  obtain ⟨e⟩ := TorusTheorem.nonempty_stabilizer_equiv hX w
  have hhom : Injective (pieceHom hx δ) :=
    (fundamentalGroupMulEquivOfPath δ).symm.injective.comp (hinj _)
  let e' : MulAction.stabilizer (FundamentalGroup ↥(piece C x) (pieceBase hx)) w ≃*
      Multiplicative Vec :=
    e.trans (AddEquiv.toMultiplicative (LinearEquiv.finTwoArrow ℤ ℤ).symm.toAddEquiv)
  refine ⟨(pieceHom hx δ).comp ((Subgroup.subtype _).comp e'.symm.toMonoidHom),
    hhom.comp (Subtype.val_injective.comp e'.symm.injective), fun g => ⟨fun hg => ?_, ?_⟩⟩
  · have hmem : g ∈ (pieceHom hx δ).range := by
      rw [range_pieceHom, MulAction.mem_stabilizer_iff, ← hv]
      exact hg.1
    obtain ⟨k, rfl⟩ := hmem
    have hk : k • w = w := hf (by rw [hfsmul, hw, hg.2])
    exact ⟨(e' ⟨k, hk⟩).toAdd, congrArg (pieceHom hx δ)
      (congrArg Subtype.val (e'.symm_apply_apply ⟨k, hk⟩))⟩
  · rintro ⟨v, rfl⟩
    set k := e'.symm (ofAdd v)
    refine ⟨?_, ?_⟩
    · rw [hv, ← MulAction.mem_stabilizer_iff, ← range_pieceHom hx δ]
      exact ⟨k.1, rfl⟩
    · rw [← hw]
      show pieceHom hx δ k.1 • f w = f w
      rw [← hfsmul, MulAction.mem_stabilizer_iff.1 k.2]

/-- **No class at a torus between two small pieces spans a normal subgroup.**  It would be a slope
of fibrations on both sides. -/
theorem false_of_normal_slope (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮)
    {y : C.surface} (γ : Path x₀ (y : M))
    (hy : ∀ s : ℝ, (s = 1 ∨ s = -1) → IsVirtuallyBoundary ↥(piece C (C.collar (y, s))))
    {a : FundamentalGroup M x₀} (ha : ¬ IsOfFinOrder a) (hn : (Subgroup.zpowers a).Normal)
    (had : a • Piece.of (W := C.surface) y.2 (qmk γ) = Piece.of y.2 (qmk γ)) : False := by
  -- the class fixes every vertex
  have hfix : ∀ v : Piece x₀ C.surfaceᶜ, a • v = v := fun v => by
    obtain ⟨g, hg⟩ := exists_smul_eq_end hM hirr hbdM h hne hC hleast hloc γ hy v
    obtain ⟨k, hk⟩ := hn.conj_mem a (Subgroup.mem_zpowers a) g⁻¹
    have hswap : a * g = g * a ^ k := by
      rw [show a ^ k = g⁻¹ * a * g by simpa using hk]
      group
    have hk' : ∀ v : Piece x₀ C.surfaceᶜ, a • v = v → a ^ k • v = v := fun v e =>
      MulAction.mem_stabilizer_iff.1
        (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 e) k)
    rcases hg with rfl | rfl
    · rw [← mul_smul, hswap, mul_smul, hk' _ (by rw [← C.minus_smul, had])]
    · rw [← mul_smul, hswap, mul_smul, hk' _ (by rw [← C.plus_smul, had])]
  have hconj : ∀ g : FundamentalGroup M x₀, g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a⁻¹ := fun g => by
    obtain ⟨j, hj⟩ := hn.conj_mem a (Subgroup.mem_zpowers a) g
    obtain ⟨i, hi⟩ := hn.conj_mem a (Subgroup.mem_zpowers a) g⁻¹
    simp only [inv_inv] at hi
    have h1 : a ^ (j * i) = a := by
      rw [zpow_mul, show a ^ j = g * a * g⁻¹ from hj, conj_zpow, show a ^ i = g⁻¹ * a * g from hi]
      group
    have h2 : j * i = 1 := injective_zpow_iff_not_isOfFinOrder.2 ha
      (show a ^ (j * i) = a ^ (1 : ℤ) by rw [h1, zpow_one])
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with rfl | rfl
    · exact .inl (hj.symm.trans (zpow_one a))
    · exact .inr (hj.symm.trans (zpow_neg_one a))
  obtain ⟨b, rfl⟩ := (Piece.smul_mk_eq_iff a y.2 γ).1 had
  -- a simple loop of the torus with a power equal to the class
  obtain ⟨T, hT, hyT⟩ : ∃ T ∈ 𝒯, (y : M) ∈ T := by
    simpa [mem_sUnion] using hC.subset y.2
  have hinc := fun T (hT : T ∈ 𝒯) => NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h hT
  have hsub : T ⊆ C.surface := hC ▸ subset_sUnion_of_mem hT
  obtain ⟨e⟩ := NormalSurfaces.TorusFamily.nonempty_homeomorph (hinc T hT)
  let i : C(T, C.surface) := ⟨inclusion hsub, continuous_inclusion _⟩
  have hcomp : connectedComponentIn C.surface y ⊆ T :=
    ((congrArg (connectedComponentIn · (y : M)) hC).trans
      (NormalSurfaces.TorusFamily.connectedComponentIn_sUnion_tori h hT hyT)).subset
  obtain ⟨b', hb'⟩ :=
    (Canon.bijective_map_inclusion_of_connectedComponentIn_subset hsub hyT hcomp).2 b
  have hb1 : b' ≠ 1 := by
    rintro rfl
    refine ha ?_
    rw [← hb', map_one, map_one]
    exact IsOfFinOrder.one
  obtain ⟨c₀, hc₀, n, hinj, hn0, hcn⟩ := exists_primitive_curve e.symm ⟨y, hyT⟩ hb1
  let δ : C(Circle, C.surface) := i.comp c₀
  have hδ1 : δ 1 = y := Subtype.ext (congrArg (Subtype.val : T → M) hc₀)
  have hδinj : Injective δ := (inclusion_injective hsub).comp hinj
  have hbδ : mapOfEq δ hδ1 (Circle.positiveGenerator 1) ^ n = b := by
    rw [← hb', ← mapOfEq_mapOfEq i c₀ hc₀ rfl, ← map_zpow, hcn, mapOfEq_rfl]
  set o : ∀ s : ℝ, Path (y : M) (C.collar (y, s)) :=
    fun s => (C.fibrePath y 0 s).cast (C.collar_zero y).symm rfl
  have hlift : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∃ S : Manifold3.SeifertFibration ↥(piece C (C.collar (y, s))),
        ∀ s' : ℝ, (s' = 1 ∨ s' = -1) → C.collar (y, s') ∈ piece C (C.collar (y, s)) →
          ∀ f : Circle → ↥(piece C (C.collar (y, s))),
            (∀ z, (f z : M) = C.collar (δ z, s')) → HasSlope S f := fun s hs => by
    have hx := mem_cutSet_end C.isOpenEmbedding y hs
    obtain ⟨hX, hXo, -, hbd, hPinj⟩ := piece_facts hM hirr hbdM h hne hC hx
    set P := piece C (C.collar (y, s))
    have := hX.connectedSpace
    have := hX.isOrientableManifold.1.locallyPathConnectedSpace
    have : PathConnectedSpace ↥P := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have : T2Space ↥P := inferInstance
    have hhom : Injective (pieceHom hx (γ.trans (o s))) :=
      (fundamentalGroupMulEquivOfPath _).symm.injective.comp (hPinj _)
    obtain ⟨as, has⟩ : ∃ as, pieceHom hx (γ.trans (o s)) as =
        (fundamentalGroupMulEquivOfPath γ).symm
          (FundamentalGroup.map (subVal C.surface) y b) := by
      refine MonoidHom.mem_range.1 ?_
      rw [range_pieceHom, MulAction.mem_stabilizer_iff]
      exact hfix _
    have hasn : ¬ IsOfFinOrder as := fun hh => ha (by
      have := hh
      rw [← (hhom).isOfFinOrder_iff, has] at this
      exact this)
    have hnormal : (Subgroup.zpowers as).Normal := ⟨fun x hx' g => by
      obtain ⟨k, rfl⟩ := hx'
      obtain ⟨j, hj⟩ := hn.conj_mem _ (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k)
        (pieceHom hx (γ.trans (o s)) g)
      refine ⟨j, hhom ?_⟩
      rw [map_zpow, map_mul, map_mul, map_inv, map_zpow, has]
      exact hj⟩
    obtain ⟨f, -, hf, -, hfs⟩ := exists_planes hx hloc hbd hPinj (γ.trans (o s))
    obtain ⟨S, hS⟩ := exists_seifertFibration_slope hX hXo
      (.inl (TorusTheorem.nonempty_seifertFibration_of_isVirtuallyBoundary hX hXo (hy s hs))) _
      as hasn hnormal fun w => hf (by rw [hfs, has]; exact hfix _)
    refine ⟨S, fun s' hs' hm k hk => ?_⟩
    let k' : C(Circle, ↥P) := ⟨k, IsEmbedding.subtypeVal.continuous_iff.2 (by
      rw [show Subtype.val ∘ k = fun z => C.collar (δ z, s') from funext hk]
      exact C.isOpenEmbedding.continuous.comp (δ.continuous.prodMk continuous_const))⟩
    have hk1 : k' 1 = (⟨C.collar (y, s'), hm⟩ : ↥P) := Subtype.ext ((hk 1).trans (by rw [hδ1]))
    let l : Path (pieceBase hx) (⟨C.collar (y, s'), hm⟩ : ↥P) := PathConnectedSpace.somePath _ _
    let g := mapOfEq k' hk1 (Circle.positiveGenerator 1)
    -- the images in the manifold
    have hleft : FundamentalGroup.map (subVal P) _ (fundamentalGroupMulEquivOfPath l as) =
        fundamentalGroupMulEquivOfPath ((γ.trans (o s)).trans (l.map continuous_subtype_val))
          ((fundamentalGroupMulEquivOfPath γ).symm
            (FundamentalGroup.map (subVal C.surface) y b)) := by
      rw [← map_mulEquivOfPath_eq (subVal P) (l := l) (a := as) rfl, ← has,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_trans (γ.trans (o s))]
      exact congrArg _ ((fundamentalGroupMulEquivOfPath _).apply_symm_apply _).symm
    have hright : FundamentalGroup.map (subVal P) _ (g ^ n) =
        fundamentalGroupMulEquivOfPath (γ.trans (o s'))
          ((fundamentalGroupMulEquivOfPath γ).symm
            (FundamentalGroup.map (subVal C.surface) y b)) := by
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
      refine Eq.trans ?_ (congrArg _
        ((fundamentalGroupMulEquivOfPath γ).apply_symm_apply _)).symm
      rw [map_pushMap y s', ← hbδ, map_zpow, map_zpow, ← mapOfEq_rfl, mapOfEq_mapOfEq _ k' hk1 rfl,
        ← mapOfEq_rfl, mapOfEq_mapOfEq _ δ hδ1 rfl]
      exact congrArg (fun r => r ^ n) (mapOfEq_congr (ContinuousMap.ext hk) _ _ _)
    have hinj' : Injective k' := fun u v huv => hδinj (congrArg Prod.fst
      (C.isOpenEmbedding.injective ((hk u).symm.trans ((congrArg Subtype.val huv).trans (hk v)))))
    have hkb : ∀ z, k' z ∈ manifoldBoundary 3 ↥P := fun z => by
      rw [hbd]
      exact ⟨(δ z, s'), hs', (hk z).symm⟩
    rcases mulEquivOfPath_eq_or_inv hconj ((γ.trans (o s)).trans (l.map continuous_subtype_val))
      (γ.trans (o s')) with hP | hP
    · refine hS k' hinj' hkb (l.cast rfl hk1) 1 n one_ne_zero hn0
        (mulEquivOfPath_cast_eq_curveClass hk1 ?_)
      rw [zpow_one]
      exact hPinj _ (hleft.trans (hP.trans hright.symm))
    · refine hS k' hinj' hkb (l.cast rfl hk1) 1 (-n) one_ne_zero (neg_ne_zero.2 hn0)
        (mulEquivOfPath_cast_eq_curveClass hk1 ?_)
      rw [zpow_one, zpow_neg]
      refine hPinj _ (hleft.trans (hP.trans ?_))
      rw [map_inv, hright]
      rfl
  obtain ⟨S, c, hcpt, hc, h0⟩ := C
  subst hC
  refine hleast _ (sdiff_singleton_ssubset.2 hT) (isTorusDecomposition_sdiff_of_hasSlope hM h hT
    hc h0 δ (fun z => (c₀ z).2) fun s hs => ?_)
  rw [hδ1]
  exact hlift s hs

/-- **The group of a manifold with a torus between two small pieces.** -/
theorem exists_solCode_or_elliptic (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮)
    {y : C.surface}
    (hy : ∀ s : ℝ, (s = 1 ∨ s = -1) → IsVirtuallyBoundary ↥(piece C (C.collar (y, s)))) :
    (∃ c, isSolCode c = true ∧
        Nonempty (listedGroup (solPresentation c) ≃* FundamentalGroup M x₀)) ∨
      ∃ (ι : Multiplicative Vec →* FundamentalGroup M x₀)
        (π : FundamentalGroup M x₀ →* Multiplicative ℤ) (t : FundamentalGroup M x₀)
        (A : Matrix (Fin 2) (Fin 2) ℤ), Injective ι ∧
        (∀ g, π g = 1 ↔ ∃ v : Vec, ι (ofAdd v) = g) ∧ π t = ofAdd 1 ∧ A.det = 1 ∧
        |A.trace| ≤ 1 ∧ ∀ v : Vec, t * ι (ofAdd v) * t⁻¹ = ι (ofAdd (A *ᵥ v)) := by
  let γ : Path x₀ (y : M) := PathConnectedSpace.somePath _ _
  set d := Piece.of (W := C.surface) y.2 (qmk γ)
  obtain ⟨ι, hι, hιd⟩ := exists_lattice hM hirr hbdM h hne hC hloc γ
  have : Infinite (Multiplicative Vec) := inferInstance
  have : Infinite (FundamentalGroup M x₀) := Infinite.of_injective ι hι
  have htf : ∀ g : FundamentalGroup M x₀, IsOfFinOrder g → g = 1 := fun g hg =>
    Manifold3.eq_one_of_isOfFinOrder_of_irreducible hM hirr hg
  have hnn : ∀ v : Vec, v ≠ 0 → ¬ (Subgroup.zpowers (ι (ofAdd v))).Normal := fun v hv hn => by
    refine false_of_normal_slope hM hirr hbdM h hne hC hloc hleast γ hy (fun hf => hv ?_) hn ?_
    · simpa using hι ((htf _ hf).trans (map_one ι).symm)
    · obtain ⟨h1, h2⟩ := (hιd _).2 ⟨v, rfl⟩
      exact C.ends_injective hloc ((C.minus_smul _ _).trans h1) ((C.plus_smul _ _).trans h2)
  -- two vertices up to translation, each with two neighbours
  have hall := exists_smul_eq_end hM hirr hbdM h hne hC hleast hloc γ hy
  rcases exists_quotientHom_of_line (G := FundamentalGroup M x₀) (C.isTree_graph hloc)
      C.preservesAdj (exists_two_neighbours_all hM hirr hbdM h hne hC hleast hloc γ hy)
      (C.adj_ends hloc d) (R := {C.minus d, C.plus d}) (toFinite _)
      (fun v => by
        obtain ⟨g, hg⟩ := hall v
        exact ⟨g⁻¹, hg.elim (fun e => .inl (by rw [← e, inv_smul_smul]))
          fun e => .inr (by rw [← e, inv_smul_smul]; rfl)⟩) with
    ⟨π, hπ, hex⟩ | ⟨π, hπ, hex⟩
  · rcases exists_code_or_normal_or_elliptic_of_int hι hπ
      (fun g => (hex g).trans (hιd g)) with hc | ⟨v, hv, hn⟩ | ⟨t, A, ht, hA, htr, hconj⟩
    · exact .inl hc
    · exact (hnn v hv hn).elim
    · exact .inr ⟨ι, π, t, A, hι, fun g => (hex g).trans (hιd g), ht, hA, htr, hconj⟩
  · rcases exists_code_or_normal_of_dihedral hι hπ (fun g => (hex g).trans (hιd g))
      (fun g hg => htf g (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [pow_two, hg]⟩)) with
      hc | ⟨v, hv, hn⟩
    · exact .inl hc
    · exact (hnn v hv hn).elim

end LowDimensionalTopology.Chambers

end
