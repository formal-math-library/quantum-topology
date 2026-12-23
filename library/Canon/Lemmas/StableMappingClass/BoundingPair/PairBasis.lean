/-
A basis of the group of a surface cut along a bounding pair.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.StableMappingClass.BoundingPair.BicollarBox
import Canon.Lemmas.StableMappingClass.BoundingPair.ClosedCoverCrossing
import Canon.Lemmas.StableMappingClass.BoundingPair.PairFree
import Canon.Lemmas.StableMappingClass.BoundingPair.PieceBasis
import Canon.Lemmas.StableMappingClass.SeparatingCurve.SplitAction

/-!
# The group of a surface cut along a bounding pair

A surface with one boundary circle is the union of pieces of types `(1, 2, 0)` and `(k, 3, 0)`
along two circles, the boundary in the second.  Its group at a point of the boundary has a basis in
which the second piece carries the first `k` handles and both circles, one of them being the last
generator, the other the word `StableMappingClass.pairWord k`, and the first piece, reached along a
path in the second, carries the handle `k`.

## Main results

* `StableMappingClass.exists_mulEquiv_pair`: the basis.
-/

open Set Function Topology

noncomputable section

namespace StableMappingClass

open Surface FundamentalGroup

variable {S : Type} [TopologicalSpace S] {k : ℕ}

/-- The class of a circle parametrised the other way round is the inverse class. -/
theorem mapOfEq_circleClass_zpow {γ γ' : C(Circle, S)} (ε : ℤˣ)
    (hγ' : ∀ z, γ' z = γ (z ^ (ε : ℤ))) (h : ContinuousMap.id S (γ' 1) = γ 1) :
    mapOfEq (ContinuousMap.id S) h (circleClass γ') = circleClass γ ^ (ε : ℤ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain rfl : γ' = γ := ContinuousMap.ext fun z => by simpa using hγ' z
    rw [Units.val_one, zpow_one]
    exact (mapOfEq_rfl_apply (ContinuousMap.id S) _).trans (map_id_apply _ _)
  · rw [Units.val_neg, Units.val_one, zpow_neg_one, FundamentalGroup.inv_def, circleClass,
      circleClass, mapOfEq_apply]
    simp only [FundamentalGroup.fromPath, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_symm]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    show γ' (Circle.exp (2 * Real.pi * t)) =
      γ (Circle.exp (2 * Real.pi * ((unitInterval.symm t : unitInterval) : ℝ)))
    rw [hγ', unitInterval.coe_symm_eq, mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi,
      one_div]
    simp

/-- Changing the name of the end of a path does not change the base point pulled back along it. -/
private theorem symm_equivOfPath_cast {x y y' : S} (P : Path x y) (h : y' = y)
    (z : FundamentalGroup S y') :
    (fundamentalGroupMulEquivOfPath (P.cast rfl h)).symm z =
      (fundamentalGroupMulEquivOfPath P).symm
        (mapOfEq (ContinuousMap.id S) (show ContinuousMap.id S y' = y from h) z) := by
  subst h
  exact (congrArg _ ((mapOfEq_rfl_apply (ContinuousMap.id S) z).trans (map_id_apply _ _))).symm

/-- The inclusion of a set maps the class of a circle in it to the class of the circle. -/
private theorem mapOfEq_circleClass_subtype {A : Set S} {γA : C(Circle, ↥A)} {γ : C(Circle, S)}
    (hγ : ∀ z, (γA z : S) = γ z) (h : (γA 1 : S) = γ 1) :
    mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ h (circleClass γA) = circleClass γ := by
  rw [mapOfEq_apply]
  simp only [circleClass, FundamentalGroup.fromPath, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hγ _))

/-- The basis, when the two circles are oriented as the two generators of the piece at the
boundary. -/
private theorem exists_mulEquiv_pair_of_oriented {C D : Set S} (hC : IsClosed C) (hD : IsClosed D)
    (hcov : C ∪ D = univ) (α β : C(Circle, S)) (hαi : Injective α) (hβi : Injective β)
    (hα : ∀ z, α z ∈ C ∧ α z ∈ D) (hβ : ∀ z, β z ∈ C ∧ β z ∈ D)
    (hαβ : Disjoint (range α) (range β)) (hcap : C ∩ D ⊆ range α ∪ range β)
    (hloc : ∀ x ∈ D ∩ C, ∃ V W : Set S, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      (∀ (u v : S) (p q : Path u v), (∀ t, p t ∈ W) → (∀ t, q t ∈ W) → p.Homotopic q) ∧
      (∀ y ∈ V ∩ D, JoinedIn (W ∩ D) y x) ∧ ∀ y ∈ V ∩ C, JoinedIn (W ∩ C) y x)
    (hCt : IsOfType ↥C 1 2 0) (hDt : IsOfType ↥D k 3 0)
    (hpC : ∀ x : ↥C, (x : S) ∈ D → ¬ IsPlanarAt x) (c : C(Circle, S)) {δ : C(Circle, ↥D)}
    (hδ : ∀ z, (δ z : S) = c z) (hδ1 : (δ 1 : S) = c 1)
    (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin (k + 2) ⊕ Fin (k + 2)))
    (hμ : μ (circleClass c) = surfaceRelator (k + 2))
    (ψD : FundamentalGroup ↥D (δ 1) ≃* FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 2))
    (hψD : ψD (circleClass δ) = FreeGroup.map Sum.inl (surfaceRelator k) *
      (FreeGroup.of (Sum.inr 0) * FreeGroup.of (Sum.inr 1)))
    {αD βD : C(Circle, ↥D)} (hαD : ∀ z, (αD z : S) = α z) (hβD : ∀ z, (βD z : S) = β z)
    (hy1 : RepresentsLoop (ψD.symm (FreeGroup.of (Sum.inr 1))) αD)
    (hy0 : RepresentsLoop (ψD.symm (FreeGroup.of (Sum.inr 0))) βD) :
    ∃ (E : FundamentalGroup S (c 1) ≃* FreeGroup (Fin (k + 2) ⊕ Fin (k + 2)))
      (P : Path (c 1) (β 1)),
      E (circleClass c) = surfaceRelator (k + 2) ∧ (∀ t, P t ∈ D) ∧
      (∀ u, ∃ p : FundamentalGroup ↥D (δ 1),
        E (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hδ1 p) = firstHandles k 2 u) ∧
      (∃ p : FundamentalGroup ↥D (δ 1), E (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hδ1 p) =
        lastHandles k 2 (FreeGroup.of (Sum.inr 1))) ∧
      (∃ p : FundamentalGroup ↥D (δ 1),
        E (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hδ1 p) = pairWord k) ∧
      (∀ j : Fin 1 ⊕ Fin 1, ∃ (b : ↥C) (hb : (b : S) = β 1) (p : FundamentalGroup ↥C b),
        E ((fundamentalGroupMulEquivOfPath P).symm
          (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hb p)) =
          lastHandles k 2 (FreeGroup.of (Sum.map (fun _ => 0) (fun _ => 0) j))) ∧
      E ((fundamentalGroupMulEquivOfPath P).symm (circleClass β)) = pairWord k ∧
      ∃ y, RepresentsLoop y α ∧ E y = (lastHandles k 2 (FreeGroup.of (Sum.inr 1)))⁻¹ := by
  let αC : C(Circle, ↥C) := ⟨fun z => ⟨α z, (hα z).1⟩, by fun_prop⟩
  let βC : C(Circle, ↥C) := ⟨fun z => ⟨β z, (hβ z).1⟩, by fun_prop⟩
  let iD : FundamentalGroup ↥D (δ 1) →* FundamentalGroup S (c 1) :=
    mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hδ1
  obtain ⟨ψC, ε, y, hψα, hy, hψy⟩ := exists_mulEquiv_two_circles hCt αC βC
    (fun z z' h => hαi (congrArg Subtype.val h)) (fun z z' h => hβi (congrArg Subtype.val h))
    (fun z => hpC _ (hα z).2) (fun z => hpC _ (hβ z).2)
    (disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ =>
      disjoint_left.1 hαβ ⟨z, rfl⟩ ⟨z', congrArg Subtype.val (hz'.trans hz.symm)⟩)
  obtain ⟨P₀, hP₀⟩ := hy0
  obtain ⟨P₁, hP₁⟩ := hy1
  obtain ⟨Q, hQ⟩ := hy
  let P : Path (c 1) (β 1) := (P₀.map continuous_subtype_val).cast hδ1.symm (hβD 1).symm
  let P' : Path (c 1) (α 1) := (P₁.map continuous_subtype_val).cast hδ1.symm (hαD 1).symm
  let QS : Path (α 1) (β 1) := (Q.map continuous_subtype_val).cast rfl rfl
  have hPD : ∀ t, P t ∈ D := fun t => (P₀ t).2
  have hP'D : ∀ t, P' t ∈ D := fun t => (P₁ t).2
  have hQC : ∀ t, QS t ∈ C := fun t => (Q t).2
  let R : Path (c 1) (α 1) := P.trans QS.symm
  let iα : FundamentalGroup ↥C (αC 1) →* FundamentalGroup S (α 1) :=
    mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ rfl
  let jC : FundamentalGroup ↥C (αC 1) →* FundamentalGroup S (c 1) :=
    (fundamentalGroupMulEquivOfPath R).symm.toMonoidHom.comp iα
  have hiαR : ∀ z, iα z = fundamentalGroupMulEquivOfPath QS.symm
      (fundamentalGroupMulEquivOfPath P (jC z)) := fun z => by
    rw [← fundamentalGroupMulEquivOfPath_trans]
    exact ((fundamentalGroupMulEquivOfPath R).apply_symm_apply _).symm
  have hQQ : ∀ f, fundamentalGroupMulEquivOfPath QS (fundamentalGroupMulEquivOfPath QS.symm f) =
      f := fun f => by
    have := fundamentalGroupMulEquivOfPath_symm_apply QS.symm f
    rwa [Path.symm_symm] at this
  -- the classes of the circles
  have hPy : fundamentalGroupMulEquivOfPath P (iD (ψD.symm (FreeGroup.of (Sum.inr 0)))) =
      circleClass β := by
    refine (mapOfEq_mulEquivOfPath (⟨Subtype.val, continuous_subtype_val⟩ : C(↥D, S)) hδ1 (hβD 1)
        P₀ _).symm.trans ?_
    rw [hP₀]
    exact mapOfEq_circleClass_subtype hβD _
  have hP'y : fundamentalGroupMulEquivOfPath P' (iD (ψD.symm (FreeGroup.of (Sum.inr 1)))) =
      circleClass α := by
    refine (mapOfEq_mulEquivOfPath (⟨Subtype.val, continuous_subtype_val⟩ : C(↥D, S)) hδ1 (hαD 1)
        P₁ _).symm.trans ?_
    rw [hP₁]
    exact mapOfEq_circleClass_subtype hαD _
  have hQy : fundamentalGroupMulEquivOfPath QS (iα y) = circleClass β := by
    refine (mapOfEq_mulEquivOfPath (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, S))
      (rfl : (αC 1 : S) = α 1) (rfl : (βC 1 : S) = β 1) Q
      _).symm.trans ?_
    rw [hQ]
    exact mapOfEq_circleClass_subtype (fun z => rfl) _
  have hjy : jC y = iD (ψD.symm (FreeGroup.of (Sum.inr 0))) := by
    show (fundamentalGroupMulEquivOfPath R).symm (iα y) = _
    rw [MulEquiv.symm_apply_eq]
    rw [fundamentalGroupMulEquivOfPath_trans, hPy, ← hQy]
    exact (fundamentalGroupMulEquivOfPath_symm_apply _ _).symm
  let l : Path (c 1) (c 1) := R.trans P'.symm
  let L : FundamentalGroup S (c 1) := fromPath (Path.Homotopic.Quotient.mk l)
  have hjα : jC (circleClass αC) = L⁻¹ * iD (ψD.symm (FreeGroup.of (Sum.inr 1))) * L := by
    show (fundamentalGroupMulEquivOfPath R).symm (iα (circleClass αC)) = _
    rw [MulEquiv.symm_apply_eq]
    have hh : R.Homotopic (l.trans P') := by
      refine Path.Homotopic.Quotient.exact ?_
      simp only [l, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    rw [fundamentalGroupMulEquivOfPath_congr hh, fundamentalGroupMulEquivOfPath_trans,
      fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply]
    refine (mapOfEq_circleClass_subtype (fun z => rfl) _).trans ?_
    rw [← hP'y]
    refine congrArg _ ?_
    show iD _ = L * (L⁻¹ * _ * L) * L⁻¹
    group
  let jD' := iD.comp ψD.symm.toMonoidHom
  let jC' := jC.comp ψC.symm.toMonoidHom
  have hgen : Subgroup.closure (insert L (range jD' ∪ range jC')) = ⊤ := by
    set G := Subgroup.closure (insert L (range jD' ∪ range jC'))
    have hiD : ∀ q, iD q ∈ G := fun q =>
      Subgroup.subset_closure (Or.inr (Or.inl ⟨ψD q, by simp [jD']⟩))
    have hjC : ∀ q, jC q ∈ G := fun q =>
      Subgroup.subset_closure (Or.inr (Or.inr ⟨ψC q, by simp [jC']⟩))
    have hLm : L ∈ G := Subgroup.subset_closure (mem_insert _ _)
    have hb : (β 1) ∈ D ∧ (β 1) ∈ C := ⟨(hβ 1).2, (hβ 1).1⟩
    have hjoin : ∀ γ : C(Circle, S), (∀ z, γ z ∈ C ∧ γ z ∈ D) → ∀ x ∈ range γ,
        JoinedIn (D ∩ C) (γ 1) x := fun γ hγ x hx =>
      ((isPathConnected_range γ.continuous).joinedIn (γ 1) (mem_range_self 1) x hx).mono
        (by rintro _ ⟨z, rfl⟩; exact ⟨(hγ z).2, (hγ z).1⟩)
    have key := closure_crossing_eq_top_of_closed_cover hD hC (by rw [union_comm, hcov])
      (isPathConnected_iff_pathConnectedSpace.2 hDt.pathConnectedSpace)
      (isPathConnected_iff_pathConnectedSpace.2 hCt.pathConnectedSpace) hb.1 hb.2 (hα 1).2 (hα 1).1
      (fun x hx => (hcap ⟨hx.2, hx.1⟩).symm.imp (hjoin β hβ x) (hjoin α hα x)) hloc
      (P.symm.trans P') (Path.trans_mem (fun t => hPD _) hP'D) QS.symm (fun t => hQC _)
    refine eq_top_iff.2 fun f _ => ?_
    have hf : fundamentalGroupMulEquivOfPath P f ∈ G.map
        (fundamentalGroupMulEquivOfPath P).toMonoidHom := by
      refine (key.ge.trans ((Subgroup.closure_le _).2 ?_)) (Subgroup.mem_top _)
      rintro g (rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩)
      · refine ⟨L⁻¹, inv_mem hLm, ?_⟩
        show fundamentalGroupMulEquivOfPath P L⁻¹ = _
        rw [fundamentalGroupMulEquivOfPath_apply]
        simp only [L, l, R, FundamentalGroup.inv_def, FundamentalGroup.toPath,
          FundamentalGroup.toArrow, FundamentalGroup.fromPath,
          Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.symm_trans_eq, Path.Homotopic.Quotient.symm_symm_eq,
          Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
      · obtain ⟨q, rfl⟩ := (fundamentalGroupMulEquivOfPath
          (P₀.cast rfl (Subtype.ext (hβD 1).symm : (⟨β 1, hb.1⟩ : ↥D) = βD 1))).surjective p
        refine ⟨iD q, hiD q, ?_⟩
        show fundamentalGroupMulEquivOfPath P (iD q) = _
        rw [← mapOfEq_rfl_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(↥D, S))]
        refine Eq.trans ?_ (mapOfEq_mulEquivOfPath (⟨Subtype.val, continuous_subtype_val⟩ : C(↥D,
            S)) hδ1
          (rfl : ((⟨β 1, hb.1⟩ : ↥D) : S) = β 1) _ q).symm
        rfl
      · obtain ⟨q, rfl⟩ := (fundamentalGroupMulEquivOfPath
          (Q.cast rfl rfl : Path (αC 1) (⟨β 1, hb.2⟩ : ↥C))).surjective p
        refine ⟨jC q, hjC q, ?_⟩
        show fundamentalGroupMulEquivOfPath P (jC q) = _
        rw [← mapOfEq_rfl_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, S))]
        refine Eq.trans ?_ (mapOfEq_mulEquivOfPath (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C,
            S))
      (rfl : (αC 1 : S) = α 1)
          (rfl : ((⟨β 1, hb.2⟩ : ↥C) : S) = β 1) _ q).symm
        show _ = fundamentalGroupMulEquivOfPath QS (iα q)
        rw [hiαR, hQQ]
    obtain ⟨f', hf', hff⟩ := hf
    rwa [← (fundamentalGroupMulEquivOfPath P).injective hff]
  have hcD : iD (circleClass δ) = circleClass c := mapOfEq_circleClass_subtype hδ _
  obtain ⟨E, hEc, hEu, hEB, hEq, hEa, hEb⟩ := exists_mulEquiv_free_of_pair μ jD' jC' L ε
    (by
      show iD (ψD.symm (FreeGroup.of (Sum.inr 0))) = jC (ψC.symm _)
      rw [← hjy, ← hψy, MulEquiv.symm_apply_apply])
    (by
      show jC (ψC.symm _) = L⁻¹ * iD (ψD.symm _) ^ (ε : ℤ) * L
      rw [show FreeGroup.of (Sum.inr 0) = ψC (circleClass αC) ^ (ε : ℤ) by
        rw [hψα, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one],
        ← map_zpow ψC, MulEquiv.symm_apply_apply, map_zpow, hjα]
      simpa using (conj_zpow (a := L⁻¹) (b := iD (ψD.symm (FreeGroup.of (Sum.inr 1))))
        (i := (ε : ℤ))))
    hgen (by
      show μ (iD (ψD.symm _)) = _
      rw [← hψD, MulEquiv.symm_apply_apply, hcD, hμ])
  have hjC : ∀ q, (fundamentalGroupMulEquivOfPath P).symm
      (fundamentalGroupMulEquivOfPath QS (iα q)) = jC q := fun q => by
    rw [hiαR, hQQ, MulEquiv.symm_apply_apply]
  refine ⟨E, P, ?_, hPD, fun u => ⟨_, hEu u⟩, ⟨(ψD.symm (FreeGroup.of (Sum.inr 1)))⁻¹, ?_⟩,
    ⟨ψD.symm _, hEq⟩, fun j => ⟨βC 1, rfl, fundamentalGroupMulEquivOfPath Q
      (ψC.symm (FreeGroup.of (Sum.inl j))), ?_⟩, ?_, ⟨iD (ψD.symm (FreeGroup.of (Sum.inr 1))),
      ?_, hEB⟩⟩
  · rw [← hcD, ← ψD.symm_apply_apply (circleClass δ), hψD]
    exact hEc
  · show E (iD _⁻¹) = _
    rw [map_inv, map_inv]
    exact inv_eq_iff_eq_inv.2 hEB
  · refine (congrArg (fun z => E ((fundamentalGroupMulEquivOfPath P).symm z))
      (mapOfEq_mulEquivOfPath (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, S))
      (rfl : (αC 1 : S) = α 1) (rfl : (βC 1 : S) = β 1) Q _)).trans ?_
    refine (congrArg E (hjC _)).trans ?_
    rcases j with j | j <;> obtain rfl : j = 0 := Subsingleton.elim _ _
    exacts [hEa, hEb]
  · rw [← hPy, MulEquiv.symm_apply_apply]
    exact hEq
  · have h : RepresentsLoop (iD (ψD.symm (FreeGroup.of (Sum.inr 1))))
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥D, S)).comp αD) :=
      RepresentsLoop.map_of_eq ⟨P₁, hP₁⟩ _ hδ1
    rwa [show (⟨Subtype.val, continuous_subtype_val⟩ : C(↥D, S)).comp αD = α from
      ContinuousMap.ext hαD] at h

/-- **The group cut along a bounding pair.**  Let the surface be the union of the closed pieces
`C` and `D` of types `(1, 2, 0)` and `(k, 3, 0)` along the cores `γ false`, `γ true` of two annuli
with open middles, the lower halves in `C`, and let the circle `c` of boundary points lie in `D`
off `C`, read as the surface relator in some marking.  Then the group at `c 1` has the basis
described above. -/
theorem exists_mulEquiv_pair [T2Space S] {e : Bool → Circle × Icc (0 : ℝ) 1 → S}
    (he : ∀ i, IsEmbedding (e i))
    (hopen : ∀ i, IsOpen (e i '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})) {C D : Set S}
    (hside : ∀ i p, ((e i p ∈ C ↔ (p.2 : ℝ) ≤ 1 / 2) ∧ (e i p ∈ D ↔ 1 / 2 ≤ (p.2 : ℝ))))
    (hdisj : Disjoint (range (e false)) (range (e true)))
    (hC : IsClosed C) (hD : IsClosed D) (hcov : C ∪ D = univ)
    (hcap : C ∩ D = ⋃ i, e i '' {p | (p.2 : ℝ) = 1 / 2})
    (hCt : IsOfType ↥C 1 2 0) (hDt : IsOfType ↥D k 3 0)
    (hpC : ∀ x : ↥C, (x : S) ∈ D → ¬ IsPlanarAt x) (c : C(Circle, S)) (hci : Injective c)
    (hcC : ∀ z, c z ∉ C) (hpD : ∀ x : ↥D, (x : S) ∈ C ∪ range c → ¬ IsPlanarAt x)
    (γ : Bool → C(Circle, S))
    (hγ : ∀ i z, γ i z = e i (z, ⟨1 / 2, by norm_num, by norm_num⟩))
    (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin (k + 2) ⊕ Fin (k + 2)))
    (hμ : μ (circleClass c) = surfaceRelator (k + 2)) {x : ↥D} (hx : (x : S) = c 1) :
    ∃ (E : FundamentalGroup S (c 1) ≃* FreeGroup (Fin (k + 2) ⊕ Fin (k + 2))) (i : Bool)
      (P : Path (c 1) (γ i 1)) (ε δ : ℤˣ),
      E (circleClass c) = surfaceRelator (k + 2) ∧ (∀ t, P t ∈ D) ∧
      (∀ u, ∃ p : FundamentalGroup ↥D x,
        E (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hx p) = firstHandles k 2 u) ∧
      (∃ p : FundamentalGroup ↥D x, E (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hx p) =
        lastHandles k 2 (FreeGroup.of (Sum.inr 1))) ∧
      (∃ p : FundamentalGroup ↥D x,
        E (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hx p) = pairWord k) ∧
      (∀ j : Fin 1 ⊕ Fin 1, ∃ (b : ↥C) (hb : (b : S) = γ i 1) (p : FundamentalGroup ↥C b),
        E ((fundamentalGroupMulEquivOfPath P).symm
          (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hb p)) =
          lastHandles k 2 (FreeGroup.of (Sum.map (fun _ => 0) (fun _ => 0) j))) ∧
      E ((fundamentalGroupMulEquivOfPath P).symm (circleClass (γ i))) = pairWord k ^ (ε : ℤ) ∧
      ∃ y, RepresentsLoop y (γ !i) ∧
        E y = lastHandles k 2 (FreeGroup.of (Sum.inr 1)) ^ (δ : ℤ) := by
  have hmid : ∀ i z, γ i z ∈ C ∧ γ i z ∈ D := fun i z => by
    rw [hγ]
    exact ⟨(hside i _).1.2 le_rfl, (hside i _).2.2 le_rfl⟩
  have hγi : ∀ i, Injective (γ i) := fun i z z' h => by
    rw [hγ, hγ] at h
    exact congrArg Prod.fst ((he i).injective h)
  have hγd : ∀ i, Disjoint (range (γ i)) (range (γ !i)) := by
    have : Disjoint (range (γ false)) (range (γ true)) := disjoint_left.2 fun y ⟨z, hz⟩ ⟨z', hz'⟩ =>
      disjoint_left.1 hdisj ⟨_, (hγ _ z).symm.trans hz⟩ ⟨_, (hγ _ z').symm.trans hz'⟩
    rintro (_ | _)
    exacts [this, this.symm]
  have hcD : ∀ z, c z ∈ D := fun z =>
    ((eq_univ_iff_forall.1 hcov) _).resolve_left (hcC z)
  let δc : C(Circle, ↥D) := ⟨fun z => ⟨c z, hcD z⟩, by fun_prop⟩
  obtain rfl : δc 1 = x := Subtype.ext hx.symm
  let γD : Bool → C(Circle, ↥D) := fun i => ⟨fun z => ⟨γ i z, (hmid i z).2⟩, by fun_prop⟩
  obtain ⟨ψD, i, hψD, ⟨ε₀, y₀, hy₀, hψy₀⟩, ε₁, y₁, hy₁, hψy₁⟩ :=
    exists_mulEquiv_three_circles hDt γD δc (fun i z z' h => hγi i (congrArg Subtype.val h))
      (fun z z' h => hci (congrArg Subtype.val h)) (fun i z => hpD _ (Or.inl (hmid i z).1))
      (fun z => hpD _ (Or.inr (mem_range_self z)))
      (disjoint_left.2 fun y ⟨z, hz⟩ ⟨z', hz'⟩ => disjoint_left.1 (hγd false) ⟨z, rfl⟩
        ⟨z', congrArg Subtype.val (hz'.trans hz.symm)⟩)
      fun i => disjoint_left.2 fun y ⟨z, hz⟩ ⟨z', hz'⟩ => hcC z' (by
        rw [show c z' = γ i z from congrArg Subtype.val (hz'.trans hz.symm)]
        exact (hmid i z).1)
  have hrev : ∀ (ε : ℤˣ) {X : Type} [TopologicalSpace X] (g : C(Circle, X)),
      ∃ g' : C(Circle, X), ∀ z, g' z = g (z ^ (ε : ℤ)) := fun ε _ _ g =>
    ⟨⟨fun z => g (z ^ (ε : ℤ)), by fun_prop⟩, fun z => rfl⟩
  have horient : ∀ (ε : ℤˣ) {g g' : C(Circle, ↥D)} {y : FundamentalGroup ↥D (δc 1)} (m : Fin 2),
      RepresentsLoop y g → (∀ z, g' z = g (z ^ (ε : ℤ))) →
      ψD y = FreeGroup.of (Sum.inr m) ^ (ε : ℤ) →
      RepresentsLoop (ψD.symm (FreeGroup.of (Sum.inr m))) g' := by
    intro ε g g' y m hy hg hm
    rcases Int.units_eq_one_or ε with rfl | rfl
    · obtain rfl : g' = g := ContinuousMap.ext fun z => by simpa using hg z
      rw [Units.val_one, zpow_one] at hm
      rwa [← hm, MulEquiv.symm_apply_apply]
    · rw [Units.val_neg, Units.val_one, zpow_neg_one] at hm
      rw [← inv_inv (FreeGroup.of (Sum.inr m)), ← hm, map_inv, MulEquiv.symm_apply_apply]
      exact hy.inv fun z => by simpa using hg z
  obtain ⟨β, hβ⟩ := hrev ε₀ (γ i)
  obtain ⟨α, hα⟩ := hrev ε₁ (γ !i)
  have hinv : ∀ ε : ℤˣ, Injective fun z : Circle => z ^ (ε : ℤ) := by
    intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl <;> intro z z' h <;> simpa using h
  have hrange : ∀ (ε : ℤˣ) {g g' : C(Circle, S)}, (∀ z, g' z = g (z ^ (ε : ℤ))) →
      range g' = range g := by
    intro ε g g' hg
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, (hg z).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨z ^ (ε : ℤ), ?_⟩
      rw [hg, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  have hbox : ∀ y ∈ D ∩ C, ∃ V W : Set S, IsOpen V ∧ y ∈ V ∧ V ⊆ W ∧
      (∀ (u v : S) (p q : Path u v), (∀ t, p t ∈ W) → (∀ t, q t ∈ W) → p.Homotopic q) ∧
      (∀ z ∈ V ∩ D, JoinedIn (W ∩ D) z y) ∧ ∀ z ∈ V ∩ C, JoinedIn (W ∩ C) z y := by
    intro y hy
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (hcap.subset ⟨hy.2, hy.1⟩)
    exact exists_box_across_core (he i) (hopen i) (hside i) hp
  have hcap' : C ∩ D ⊆ range α ∪ range β := by
    intro y hy
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 (hcap.subset hy)
    have hj : e j p ∈ range (γ j) :=
      ⟨p.1, (hγ j p.1).trans (congrArg (e j) (Prod.ext rfl (Subtype.ext hp.symm)))⟩
    rw [hrange ε₁ hα, hrange ε₀ hβ]
    cases i <;> cases j <;> first | exact Or.inl hj | exact Or.inr hj
  obtain ⟨E, P, hEc, hPD, hEu, hEB, hEq, hEC, hEβ, y, hy, hEy⟩ :=
    exists_mulEquiv_pair_of_oriented hC hD hcov α β
      (fun z z' h => hinv ε₁ (hγi _ ((hα z).symm.trans (h.trans (hα z')))))
      (fun z z' h => hinv ε₀ (hγi _ ((hβ z).symm.trans (h.trans (hβ z')))))
      (fun z => hα z ▸ hmid _ _) (fun z => hβ z ▸ hmid _ _)
      (by rw [hrange ε₁ hα, hrange ε₀ hβ]; exact (hγd i).symm) hcap' hbox hCt hDt hpC c
      (δ := δc) (fun z => rfl) hx μ hμ ψD hψD
      (αD := ⟨fun z => ⟨α z, hα z ▸ (hmid _ _).2⟩, by fun_prop⟩)
      (βD := ⟨fun z => ⟨β z, hβ z ▸ (hmid _ _).2⟩, by fun_prop⟩) (fun z => rfl) (fun z => rfl)
      (horient ε₁ 1 hy₁ (fun z => Subtype.ext (hα z)) hψy₁)
      (horient ε₀ 0 hy₀ (fun z => Subtype.ext (hβ z)) hψy₀)
  have hβ1 : β 1 = γ i 1 := by rw [hβ, one_zpow]
  refine ⟨E, i, P.cast rfl hβ1.symm, ε₀, -ε₁, hEc, hPD, hEu, hEB, hEq, fun j => ?_, ?_, ?_⟩
  · obtain ⟨b, hb, p, hp⟩ := hEC j
    refine ⟨b, hb.trans hβ1, p, ?_⟩
    rw [← hp, symm_equivOfPath_cast]
    have hm : ∀ q, mapOfEq (ContinuousMap.id S) (show ContinuousMap.id S (γ i 1) = β 1 from
        hβ1.symm)
        (mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, S)) (hb.trans hβ1) q) =
        mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, S)) hb q := fun q => by
      rw [← MonoidHom.comp_apply, mapOfEq_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, S))
        (ContinuousMap.id S) (hb.trans hβ1) (show ContinuousMap.id S (γ i 1) = β 1 from hβ1.symm)
        (show ((ContinuousMap.id S).comp ⟨Subtype.val, continuous_subtype_val⟩) b = β 1 from hb)]
      rfl
    rw [hm]
  · rw [symm_equivOfPath_cast, ← hEβ]
    have := mapOfEq_circleClass_zpow ε₀ (fun z => show γ i z = β (z ^ (ε₀ : ℤ)) by
      rw [hβ, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]) hβ1.symm
    rw [this, map_zpow, map_zpow]
  · rcases Int.units_eq_one_or ε₁ with rfl | rfl
    · refine ⟨y, ?_, ?_⟩
      · rwa [← show α = γ !i from ContinuousMap.ext fun z => by simpa using hα z]
      · rw [hEy, Units.val_neg, Units.val_one, zpow_neg_one]
    · refine ⟨y⁻¹, hy.inv fun z => ?_, ?_⟩
      · rw [hα]
        simp
      · rw [map_inv, hEy, inv_inv, neg_neg, Units.val_one, zpow_one]

end StableMappingClass
