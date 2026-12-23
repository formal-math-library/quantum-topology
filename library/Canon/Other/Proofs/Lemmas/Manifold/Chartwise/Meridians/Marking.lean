import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.EndModel
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarEnds
import Canon.Other.Proofs.Lemmas.Topology.LoopClass

/-!
# The marking of a cut system read in the cut shell

If a cut surface is read in the shell cut along edges, then in a planar model of the complement
of the cores the ends go to conjugates of the side meridians or their inverses. The senses agree,
so by Artin's characterisation every loop of the cut shell comes from the complement. Hence two
such surfaces correspond: loops off the cores to loops off the cores, and each side to the side
over the same meridian, run one way or the other.

## Main results

* `Canon.AxisPunctures.surjective_of_endWord`: Artin's criterion with senses;
* `Canon.GraphThickening.EndModel.hom_surjective`: the cut shell has no other loops;
* `Canon.GraphThickening.EndModel.exists_marking`: the correspondence of two surfaces.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

/-- The complement of cores does not depend on the numbering of the bands. -/
theorem coreCompl_comp_equiv {ι κ X : Type*} (e : ι → ℝ × ℝ → X) (ψ : κ ≃ ι) :
    coreCompl (fun i => e (ψ i)) = coreCompl e :=
  Set.ext fun _ => ψ.forall_congr_left.trans (by simp [coreCompl])

namespace AxisPunctures

/-- A tie conjugated is a tie by another path. -/
theorem conj_tie {X : Type*} [TopologicalSpace X] {x a : X} (g : FundamentalGroup X x)
    (w : Quotient x a) (c : Quotient a a) :
    g * tie w c * g⁻¹ = tie ((FundamentalGroup.toPath g).symm.trans w) c := by
  rw [← tie_tie]
  change (FundamentalGroup.toPath g).symm.trans ((tie w c).trans g) =
    ((FundamentalGroup.toPath g).symm.trans (tie w c)).trans (FundamentalGroup.toPath g).symm.symm
  induction g using Path.Homotopic.Quotient.ind with | mk s => ?_
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

/-- An endomorphism that takes the element of each end to a conjugate of it or of its inverse is
surjective. -/
theorem surjective_of_endWord {n : ℕ}
    (Ψ : FundamentalGroup (complement n) (base n) →* FundamentalGroup (complement n) (base n))
    (h : ∀ l, ∃ g, ∃ δ : ℤˣ, Ψ (endWord l) = g * endWord l ^ (δ : ℤ) * g⁻¹) :
    Surjective Ψ := by
  choose g δ hg using h
  have hδ := units_eq_of_endWord Ψ fun l => ⟨g l, hg l⟩
  let L : FreeGroup (Fin n) ≃* FundamentalGroup (complement n) (base n) :=
    MulEquiv.ofBijective _ (bijective_lift_lasso n)
  have hL : ∀ c, L (FreeGroup.of c) = endWord (some c) := fun c => by simp [L, endWord]
  set P := (List.ofFn fun c : Fin n => FreeGroup.of c).prod with hP
  have hLp : L P = endWord none := by
    rw [hP, map_list_prod, List.map_ofFn, endWord, ← prod_lasso]
    exact congrArg (fun f : Fin n → _ => (List.ofFn f).prod) (funext hL)
  let φ : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
    L.symm.toMonoidHom.comp (Ψ.comp L.toMonoidHom)
  have hφ : ∀ a l, L a = endWord l →
      φ a = L.symm (g l) * a ^ (δ none : ℤ) * (L.symm (g l))⁻¹ := fun a l ha => L.injective (by
    rw [map_mul, map_mul, map_inv, map_zpow, L.apply_symm_apply, ha, ← hδ l, ← hg l, ← ha]
    exact L.apply_symm_apply _)
  -- Artin's criterion
  have artin : ∀ φ' : FreeGroup (Fin n) →* FreeGroup (Fin n),
      (∀ c, ∃ i g, φ' (.of c) = g * .of i * g⁻¹) → ∀ g₀, φ' P = g₀ * P * g₀⁻¹ →
        Surjective φ' := fun φ' h1 g₀ h2 => by
    obtain ⟨β, hβ⟩ := BraidGroup.exists_artinAction_eq_conj φ' h1 h2
    rw [show ⇑φ' = MulAut.conj g₀ ∘ BraidGroup.artinAction β from
      funext fun a => (hβ a).trans rfl]
    exact (MulAut.conj g₀).surjective.comp (BraidGroup.artinAction β).surjective
  have hsurj : Surjective φ := by
    rcases Int.units_eq_one_or (δ none) with h1 | h1
    · exact artin φ (fun c => ⟨c, _, by simpa [h1] using hφ _ _ (hL c)⟩) _
        (by simpa [h1] using hφ _ _ hLp)
    · -- the letters backwards and inverted
      let τ : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
        FreeGroup.lift fun c => (FreeGroup.of c.rev)⁻¹
      have hτ : τ P = P⁻¹ := by
        rw [hP, map_list_prod, List.map_ofFn, List.prod_inv_reverse, List.map_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
        simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, comp_apply]
        simp [τ, Fin.rev, Nat.sub_sub, Nat.add_comm]
      refine Surjective.of_comp (f := φ) (g := τ) (artin (φ.comp τ)
        (fun c => ⟨c.rev, L.symm (g (some c.rev)), ?_⟩) (L.symm (g none)) ?_)
      · rw [MonoidHom.comp_apply, show τ (.of c) = (.of c.rev)⁻¹ from FreeGroup.lift_apply_of,
          map_inv, hφ _ _ (hL c.rev), h1]
        simp [mul_assoc]
      · rw [MonoidHom.comp_apply, hτ, map_inv, hφ _ _ hLp, h1]
        simp [mul_assoc]
  intro y
  obtain ⟨a, ha⟩ := hsurj (L.symm y)
  exact ⟨L a, L.symm.injective ha⟩

end AxisPunctures

open AxisPunctures

namespace IsLoopClass

variable {X : Type*} [TopologicalSpace X] {x p : X} {z z' : FundamentalGroup X x}

/-- Two classes of one loop are conjugate up to inverse. -/
theorem exists_eq_conj {m : Quotient p p} (h : IsLoopClass z m) (h' : IsLoopClass z' m) :
    ∃ g, ∃ δ : ℤˣ, z = g * z' ^ (δ : ℤ) * g⁻¹ :=
  have ⟨g, hg⟩ := h'.exists_conj h
  hg.elim (fun e => ⟨g, 1, by simp [e]⟩) fun e => ⟨g, -1, by simp [e]⟩

end IsLoopClass

namespace GraphThickening

variable {X : Type*} [TopologicalSpace X] {T : GraphThickening X}
  {E : Finset (Fin T.edgeCount)} {S S' : ClosedOrientedManifold 2} {p : C(S.carrier, T.shell)}
  {p' : C(S'.carrier, T.shell)}

namespace EndModel

/-- The complement of the cores is path connected. -/
theorem pathConnectedSpace (M : EndModel p E) : PathConnectedSpace (coreCompl M.band) :=
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  isPathConnected_iff_pathConnectedSpace.1
    ((isOpen_coreCompl M.isAnnularBand).isConnected_iff_isPathConnected.1 M.isConnected)

/-- Every loop of the cut shell comes from the complement of the cores. -/
theorem hom_surjective [ConnectedSpace S.carrier] (M : EndModel p E)
    (hmodel : T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E)
    (hE : 1 ≤ E.card) (hS : homTwoCard S.carrier = 2 ^ (2 * E.card)) :
    Surjective M.hom := by
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = 2 * E.card := ⟨2 * E.card - 1, by omega⟩
  obtain ⟨-, φ, ε, r, Φ, hε, hΦ, hprod⟩ := exists_mulEquiv_cutShell hmodel hn M.target
  obtain ⟨P, hP⟩ := exists_planarModel M.isAnnularBand M.disjoint M.isConnected hS
    ((Equiv.prodCongr M.edge (Equiv.refl Bool)).trans (φ.symm.trans finSuccEquivLast))
  let L : FreeGroup (Fin n) ≃* FundamentalGroup (complement n) (AxisPunctures.base n) :=
    MulEquiv.ofBijective _ (bijective_lift_lasso n)
  have hL : ∀ c, L (FreeGroup.of c) = lasso n c := fun c => by simp [L]
  let Θ := L.symm.trans Φ
  -- the elements of the ends go to end classes
  have hΘ : ∀ l, T.IsEndClass (Θ (endWord l))
      (((φ (finSuccEquivLast.symm l)).1 : Fin T.edgeCount), (φ (finSuccEquivLast.symm l)).2) := by
    intro l
    have hloop : ∀ c, T.IsEndClass (FundamentalGroup.fromPath (((cls (r c)).trans
        (cls (T.meridianLoop (φ c).1 (sideProgress_mem (φ c).2).1
          (meridian_side_mem_cutShell (φ c).2)))).trans (cls (r c)).symm) ^ ε c)
        (((φ c).1 : Fin T.edgeCount), (φ c).2) := fun c => by
      rcases hε c with h | h <;> rw [h]
      · rw [zpow_one]
        exact ⟨meridian_side_mem_cutShell _, _, .inl rfl⟩
      · rw [zpow_neg_one]
        exact IsEndClass.inv ⟨meridian_side_mem_cutShell _, _, .inl rfl⟩
    cases l with
    | some j =>
      rw [finSuccEquivLast_symm_some,
        show Θ (endWord (some j)) = Φ (FreeGroup.of j) from
          congrArg Φ (L.symm_apply_eq.2 (hL j).symm), hΦ]
      exact hloop _
    | none =>
      rw [finSuccEquivLast_symm_none,
        show Θ (endWord none) = Φ (List.ofFn FreeGroup.of).prod from
          congrArg Φ (L.symm_apply_eq.2 (by
            rw [map_list_prod, List.map_ofFn, endWord, ← prod_lasso]
            exact congrArg (fun f : Fin n → _ => (List.ofFn f).prod) (funext hL).symm)),
        eq_inv_of_mul_eq_one_left hprod]
      exact (hloop _).inv
  -- loops of the model as loops off the cores
  have := M.pathConnectedSpace
  let hom₀ : C(complement n, coreCompl M.band) := (P.homeomorph : C(_, _))
  let α := (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (hom₀ (AxisPunctures.base n)) M.base)).toMonoidHom.comp
    (FundamentalGroup.map hom₀ (AxisPunctures.base n))
  refine Surjective.of_comp (g := α) fun y => ?_
  suffices h : ∀ l, ∃ g, ∃ δ : ℤˣ, Θ.symm.toMonoidHom.comp (M.hom.comp α) (endWord l) =
      g * endWord l ^ (δ : ℤ) * g⁻¹ by
    obtain ⟨a, ha⟩ := surjective_of_endWord _ h (Θ.symm y)
    exact ⟨a, Θ.symm.injective ha⟩
  intro l
  obtain ⟨k, b, hkb⟩ : ∃ k b, φ (finSuccEquivLast.symm l) = (M.edge k, b) :=
    ⟨M.edge.symm (φ (finSuccEquivLast.symm l)).1, _, by simp; rfl⟩
  obtain rfl : P.endEquiv (k, b) = l := by simp [hP, ← hkb]
  obtain ⟨r₀, hr₀, hr₀'⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < P.radius :=
    ⟨_, half_pos P.radius_pos, half_lt_self P.radius_pos⟩
  have hu : 0 < coreSide b * (coreSide b * r₀) := by
    rwa [← mul_assoc, coreSide_mul_self, one_mul]
  have hcirc : IsLoopClass (endWord (P.endEquiv (k, b)))
      (cls (endCircle (P.endEquiv (k, b)) hr₀ (P.radius_mul_le hr₀'))) := by
    let w := ((PathConnectedSpace.somePath (P.homeomorph (AxisPunctures.base n))
      (P.homeomorph (endPt (P.endEquiv (k, b)) hr₀ (P.radius_mul_le hr₀')))).map
        P.homeomorph.symm.continuous).cast (P.homeomorph.symm_apply_apply _).symm
          (P.homeomorph.symm_apply_apply _).symm
    obtain ⟨d, hd⟩ := exists_tie_endCircle_eq_conj _ hr₀ (P.radius_mul_le hr₀') (cls w)
    refine ⟨(FundamentalGroup.toPath d⁻¹).symm.trans (cls w), .inl ?_⟩
    change _ = tie _ _
    rw [← conj_tie, hd]
    group
  have hedge : IsLoopClass (α (endWord (P.endEquiv (k, b))))
      (cls (coreEdge M.isAnnularBand M.disjoint k (right_ne_zero_of_mul hu.ne'))) := by
    refine (IsLoopClass.congr ((hcirc.map hom₀)) ?_).base _
    rcases Int.units_eq_one_or (P.sign (k, b)) with h | h
    · refine .inl fun t => Subtype.ext ?_
      have h2 := P.toFun_endPoint (k, b) r₀ t hr₀ hr₀'
      simp [h] at h2
      exact h2.symm
    · refine .inr fun t => Subtype.ext ?_
      change M.band k ((t : ℝ), coreSide b * r₀) = P.toFun (endPoint _ r₀ ((σ t : I) : ℝ))
      have h2 := P.toFun_endPoint (k, b) r₀ ((t : ℝ) - 1) hr₀ hr₀'
      rw [h, show ((((-1 : ℤˣ) : ℤ) : ℝ)) * ((t : ℝ) - 1) = 1 - (t : ℝ) by simp] at h2
      rw [unitInterval.coe_symm_eq, h2,
        ← (M.isAnnularBand k).periodic ((t : ℝ) - 1), sub_add_cancel]
  have h1 := hΘ (P.endEquiv (k, b))
  rw [hkb] at h1
  obtain ⟨g, δ, hg⟩ :=
    (M.isEndClass k b _ hu _ hedge).2.exists_eq_conj h1.2
  refine ⟨Θ.symm g, δ, ?_⟩
  change Θ.symm (M.hom (α _)) = _
  rw [hg, map_mul, map_mul, map_inv, map_zpow, Θ.symm_apply_apply]

/-- Two cut surfaces read in one cut shell correspond: the loops off the cores of the first go to
such loops of the second and each side to the side over the same meridian, in either sense. -/
theorem exists_marking [ConnectedSpace S'.carrier] (M : EndModel p E) (M' : EndModel p' E)
    (hmodel : T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E)
    (hE : 1 ≤ E.card) (hS' : homTwoCard S'.carrier = 2 ^ (2 * E.card))
    (hp' : Bijective (FundamentalGroup.map p' (M'.base : S'.carrier))) :
    ∃ (q : Path (p (M.base : S.carrier)) (p' (M'.base : S'.carrier)))
      (θ : FundamentalGroup S.carrier M.base →* FundamentalGroup S'.carrier M'.base),
      (∀ a, FundamentalGroup.map p' (M'.base : S'.carrier) (θ a) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath q
          (FundamentalGroup.map p (M.base : S.carrier) a)) ∧
      (∀ l : Path (M.base : S.carrier) M.base, (∀ t, l t ∈ coreCompl M.band) →
        ∃ l' : Path (M'.base : S'.carrier) M'.base,
          (∀ t, l' t ∈ coreCompl fun i => M'.band (M'.edge.symm (M.edge i))) ∧
          θ (FundamentalGroup.fromPath (cls l)) = FundamentalGroup.fromPath (cls l')) ∧
      ∃ η : Fin E.card × Bool → ℤˣ, ∀ k : Fin E.card × Bool,
        ∃ (r : Path (M.base : S.carrier) (M.band k.1 (0, coreSide k.2)))
          (r' : Path (M'.base : S'.carrier)
            (M'.band (M'.edge.symm (M.edge k.1)) (0, coreSide k.2))),
          (∀ t, r t ∈ coreCompl M.band) ∧
          (∀ t, r' t ∈ coreCompl fun i => M'.band (M'.edge.symm (M.edge i))) ∧
          θ (tie (cls r) (cls (bandEdge (M.isAnnularBand k.1) (coreSide k.2)))) =
            tie (cls r') (cls (bandEdge (M'.isAnnularBand (M'.edge.symm (M.edge k.1)))
              (coreSide k.2))) ^ (η k : ℤ) := by
  have hsurj := M'.hom_surjective hmodel hE hS'
  have := M.pathConnectedSpace
  have := M'.pathConnectedSpace
  have := isPathConnected_iff_pathConnectedSpace.1 hmodel.1
  have hcc : coreCompl (fun i => M'.band (M'.edge.symm (M.edge i))) = coreCompl M'.band :=
    coreCompl_comp_equiv M'.band (M.edge.trans M'.edge.symm)
  let w := PathConnectedSpace.somePath M.target M'.target
  let q : Path (p (M.base : S.carrier)) (p' (M'.base : S'.carrier)) :=
    (M.track.trans (w.map (setInclusion (B := T.shell) sdiff_subset).continuous)).trans
      M'.track.symm
  let θ : FundamentalGroup S.carrier M.base →* FundamentalGroup S'.carrier M'.base :=
    (MulEquiv.ofBijective _ hp').symm.toMonoidHom.comp
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).toMonoidHom.comp
        (FundamentalGroup.map p (M.base : S.carrier)))
  have hθ : ∀ a, FundamentalGroup.map p' (M'.base : S'.carrier) (θ a) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath q
        (FundamentalGroup.map p (M.base : S.carrier) a) := fun a =>
    (MulEquiv.ofBijective _ hp').apply_symm_apply _
  let ι : C(coreCompl M.band, S.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let ι' : C(coreCompl M'.band, S'.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have key : ∀ a a', M'.hom a' = FundamentalGroup.fundamentalGroupMulEquivOfPath w (M.hom a) →
      θ (FundamentalGroup.map ι M.base a) = FundamentalGroup.map ι' M'.base a' := fun a a' h => by
    apply hp'.1
    refine (hθ _).trans ?_
    change FundamentalGroup.fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.map p (ι M.base) (FundamentalGroup.map ι M.base a)) =
        FundamentalGroup.map p' (ι' M'.base) (FundamentalGroup.map ι' M'.base a')
    have h' := ((M'.hom_eq a').symm.trans
      ((congrArg (FundamentalGroup.map (setInclusion (B := T.shell) sdiff_subset) M'.target)
        h).trans
        (map_equivOfPath _ w _))).trans
      (congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (w.map (setInclusion (B := T.shell) sdiff_subset).continuous)) (M.hom_eq a))
    rw [← fundamentalGroup_map_comp, ← fundamentalGroup_map_comp, equivOfPath_trans,
      equivOfPath_trans, equivOfPath_symm, MulEquiv.symm_apply_eq]
    exact h'.symm
  refine ⟨q, θ, hθ, fun l hl => ?_, ?_⟩
  · obtain ⟨a', ha'⟩ := hsurj (FundamentalGroup.fundamentalGroupMulEquivOfPath w
      (M.hom (FundamentalGroup.fromPath (cls (pathInSet (a := M.base) (b := M.base) l hl)))))
    obtain ⟨l', hl'⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a')
    refine ⟨l'.map continuous_subtype_val, fun t => by rw [hcc]; exact (l' t).2, ?_⟩
    rw [show a' = FundamentalGroup.fromPath (cls l') from hl'.symm] at ha'
    exact key _ _ ha'
  suffices h : ∀ k : Fin E.card × Bool, ∃ (η : ℤˣ)
      (r : Path (M.base : S.carrier) (M.band k.1 (0, coreSide k.2)))
      (r' : Path (M'.base : S'.carrier) (M'.band (M'.edge.symm (M.edge k.1)) (0, coreSide k.2))),
      (∀ t, r t ∈ coreCompl M.band) ∧
      (∀ t, r' t ∈ coreCompl fun i => M'.band (M'.edge.symm (M.edge i))) ∧
      θ (tie (cls r) (cls (bandEdge (M.isAnnularBand k.1) (coreSide k.2)))) =
        tie (cls r') (cls (bandEdge (M'.isAnnularBand (M'.edge.symm (M.edge k.1)))
          (coreSide k.2))) ^ (η : ℤ) by
    choose η r r' hr using h
    exact ⟨η, fun k => ⟨r k, r' k, hr k⟩⟩
  rintro ⟨k, b⟩
  have hb := coreSide_ne_zero b
  have hb' : 0 < coreSide b * coreSide b := by rw [coreSide_mul_self]; exact one_pos
  set k' := M'.edge.symm (M.edge k)
  let E₁ := coreEdge M.isAnnularBand M.disjoint k hb
  let E₂ := coreEdge M'.isAnnularBand M'.disjoint k' hb
  let r₀ := PathConnectedSpace.somePath M.base
    (⟨_, apply_mem_coreCompl M.isAnnularBand M.disjoint k (q := (0, coreSide b)) hb⟩ :
      coreCompl M.band)
  let r₁ := PathConnectedSpace.somePath M'.base
    (⟨_, apply_mem_coreCompl M'.isAnnularBand M'.disjoint k' (q := (0, coreSide b)) hb⟩ :
      coreCompl M'.band)
  have h1 := (M.isEndClass k b _ hb' (tie (cls r₀) (cls E₁)) ⟨cls r₀, .inl rfl⟩).base w
  have h2 := M'.isEndClass k' b _ hb' (tie (cls r₁) (cls E₂)) ⟨cls r₁, .inl rfl⟩
  rw [Equiv.apply_symm_apply] at h2
  obtain ⟨g, δ, hg⟩ := h1.2.exists_eq_conj h2.2
  obtain ⟨γ, rfl⟩ := hsurj g
  obtain ⟨r₂, hr₂⟩ := Path.Homotopic.Quotient.mk_surjective
    ((FundamentalGroup.toPath γ).symm.trans (cls r₁))
  refine ⟨δ, r₀.map continuous_subtype_val, r₂.map continuous_subtype_val, fun t => (r₀ t).2,
    fun t => by rw [hcc]; exact (r₂ t).2, ?_⟩
  have hk := key (tie (cls r₀) (cls E₁)) (γ * tie (cls r₁) (cls E₂) ^ (δ : ℤ) * γ⁻¹)
    (by rw [map_mul, map_mul, map_inv, map_zpow, ← hg])
  rw [← conj_zpow, conj_tie, ← hr₂, map_zpow, map_tie, map_tie] at hk
  exact hk

end EndModel

end GraphThickening

end Canon

end
