import Canon.Other.Proofs.Lemmas.LinkHomology.BracketEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleHomology

/-!
# A third Reidemeister move gives a homotopy equivalence

The two acyclic summands of the splitting are contractible, so the bracket retracts onto the
essential summand up to homotopy, and the brackets of the two diagrams of the move are homotopy
equivalent. Unlike an isomorphism of homology, this passes to mirror images.
-/

namespace Canon.LinkHomology

open LinearMap

variable {R : Type*} [CommRing R]

/-- A complex retracts up to homotopy onto the essential summand of its triangle blocks. -/
theorem TriangleBlocks.exists_retraction {M : Type*} [AddCommGroup M] [Module R M]
    {d : M →ₗ[R] M} (T : TriangleBlocks d) :
    ∃ π h : M →ₗ[R] M, (∀ x, π x ∈ T.essential) ∧ (∀ x ∈ T.essential, π x = x) ∧
      (∀ x, x - π x ∈ T.bottom ⊔ T.circle) ∧ (∀ x, π (d x) = d (π x)) ∧
      ∀ x, x - π x = d (h x) + h (d x) := by
  let A := range (T.proj 0)
  let E := range T.unit
  -- the coordinates `u + a + d b + z + d w`
  let Φ : (T.essential × A × A × E × E) →ₗ[R] M :=
    T.essential.subtype ∘ₗ fst R _ _ + (A.subtype ∘ₗ fst R _ _ +
      ((d ∘ₗ A.subtype) ∘ₗ fst R _ _ + (E.subtype ∘ₗ fst R _ _ +
        (d ∘ₗ E.subtype) ∘ₗ snd R _ _) ∘ₗ snd R _ _) ∘ₗ snd R _ _) ∘ₗ snd R _ _
  have hΦ : ∀ v, Φ v = (v.1 : M) +
      ((v.2.1 : M) + (d v.2.2.1 + ((v.2.2.2.1 : M) + d v.2.2.2.2))) := fun v => rfl
  have hA : ∀ a : A, d (a : M) = 0 → a = 0 := by
    rintro ⟨_, x, rfl⟩ ha
    exact Subtype.ext (T.split_injective x 0 (by simp [show d (T.proj 0 x) = 0 from ha]))
  have hE : ∀ z : E, d (z : M) = 0 → z = 0 := by
    rintro ⟨_, x, rfl⟩ hz
    refine Subtype.ext ?_
    have h := T.d_unit x
    rw [show d (T.unit x) = 0 from hz, map_zero] at h
    show T.unit x = 0
    rw [← T.unit_proj, neg_eq_zero.1 h.symm, map_zero]
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun v hv => ?_
    rw [hΦ, ← add_assoc (v.2.1 : M), ← add_assoc (v.1 : M)] at hv
    obtain ⟨h1, h2, h3⟩ := T.eq_zero_of_add_eq_zero v.1.2
      (Submodule.add_mem_sup v.2.1.2 (Submodule.mem_map_of_mem v.2.2.1.2))
      (Submodule.add_mem_sup v.2.2.2.1.2 (Submodule.mem_map_of_mem v.2.2.2.2.2)) hv
    have ha : v.2.1 = 0 := hA _ (by simpa [T.d_d] using congrArg d h2)
    have hz : v.2.2.2.1 = 0 := hE _ (by simpa [T.d_d] using congrArg d h3)
    rw [ha, Submodule.coe_zero, zero_add] at h2
    rw [hz, Submodule.coe_zero, zero_add] at h3
    exact Prod.ext (Subtype.ext h1) (Prod.ext ha (Prod.ext (hA _ h2) (Prod.ext hz (hE _ h3))))
  have hsurj : Function.Surjective Φ := by
    intro m
    obtain ⟨u, hu, v, hv, w, hw, rfl⟩ := T.exists_decomposition m
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨z, hz, _, ⟨e, he, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
    exact ⟨(⟨u, hu⟩, ⟨a, ha⟩, ⟨b, hb⟩, ⟨z, hz⟩, ⟨e, he⟩), by rw [hΦ]; abel⟩
  let Ψ := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  let π : M →ₗ[R] M := T.essential.subtype ∘ₗ fst R _ _ ∘ₗ Ψ.symm.toLinearMap
  let h : M →ₗ[R] M := (A.subtype ∘ₗ fst R _ _ + (E.subtype ∘ₗ snd R _ _) ∘ₗ snd R _ _) ∘ₗ
    snd R _ _ ∘ₗ snd R _ _ ∘ₗ Ψ.symm.toLinearMap
  have hπ : ∀ v, π (Φ v) = v.1 := fun v =>
    congrArg (fun w => (w.1 : M)) (Ψ.symm_apply_apply v)
  have hh : ∀ v, h (Φ v) = (v.2.2.1 : M) + (v.2.2.2.2 : M) := fun v =>
    congrArg (fun w => ((w.2.2.1 : A) : M) + ((w.2.2.2.2 : E) : M)) (Ψ.symm_apply_apply v)
  have hd : ∀ v, d (Φ v) = Φ (⟨d v.1, T.map_essential_le (Submodule.mem_map_of_mem v.1.2)⟩,
      0, v.2.1, 0, v.2.2.2.1) := fun v => by
    rw [hΦ, hΦ]
    simp [T.d_d]
  refine ⟨π, h, fun x => (Ψ.symm x).1.2, fun x hx => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have := hπ (⟨x, hx⟩, 0)
    simpa [hΦ] using this
  all_goals obtain ⟨v, rfl⟩ := hsurj x
  · rw [hπ, hΦ, add_sub_cancel_left]
    exact Submodule.mem_sup.2 ⟨_,
      Submodule.add_mem_sup v.2.1.2 (Submodule.mem_map_of_mem v.2.2.1.2), _,
      Submodule.add_mem_sup v.2.2.2.1.2 (Submodule.mem_map_of_mem v.2.2.2.2.2), by abel⟩
  · rw [hd, hπ, hπ]
  · rw [hd, hπ, hh, hh, hΦ]
    simp only [map_add]
    abel

theorem TriangleBlocks.disjoint_essential {M : Type*} [AddCommGroup M] [Module R M]
    {d : M →ₗ[R] M} (T : TriangleBlocks d) : Disjoint T.essential (T.bottom ⊔ T.circle) :=
  Submodule.disjoint_def.2 fun x hx hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    exact neg_eq_zero.1 (T.eq_zero_of_add_eq_zero (T.essential.neg_mem hx) ha hb (by abel)).1

/-- A retraction carries a submodule that the decomposition respects into itself. -/
theorem TriangleBlocks.retraction_mem {M : Type*} [AddCommGroup M] [Module R M]
    {d : M →ₗ[R] M} (T : TriangleBlocks d) {π : M →ₗ[R] M} (hπ : ∀ x, π x ∈ T.essential)
    (hker : ∀ x, x - π x ∈ T.bottom ⊔ T.circle) {S : Submodule R M} (hd : ∀ x ∈ S, d x ∈ S)
    (hproj : ∀ i, ∀ x ∈ S, T.proj i x ∈ S) (hunit : ∀ x ∈ S, T.unit x ∈ S)
    (hsplit : ∀ b ∈ S, ∃ w ∈ S, ∃ x, T.proj 1 b = T.proj 1 (d (T.proj 0 w)) + T.unit x)
    {m : M} (hm : m ∈ S) : π m ∈ S := by
  obtain ⟨u, hu, v, hv, w, hw, h, huS⟩ := T.exists_decomposition_mem hd hproj hunit hsplit hm
  have hsub : u - π m ∈ T.bottom ⊔ T.circle := by
    have h' := (T.bottom ⊔ T.circle).sub_mem (hker m) (Submodule.add_mem_sup hv hw)
    rwa [show m - π m - (v + w) = u - π m by rw [h]; abel] at h'
  rw [← sub_eq_zero.1 (Submodule.disjoint_def.1 T.disjoint_essential _
    (T.essential.sub_mem hu (hπ m)) hsub)]
  exact huS

/-- A transfer of triangle blocks gives a homotopy equivalence of the complexes: the retraction
onto the essential summand followed by the map between the essential summands, and the inverse of
that map after the other retraction. -/
theorem TriangleTransfer.exists_homotopyInverse {M M' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {d : M →ₗ[R] M} {d' : M' →ₗ[R] M'} {T : TriangleBlocks d}
    {T' : TriangleBlocks d'} (F : TriangleTransfer T T') :
    ∃ (π : M →ₗ[R] M) (π' : M' →ₗ[R] M') (g : M' →ₗ[R] M) (h : M →ₗ[R] M) (h' : M' →ₗ[R] M'),
      ((∀ x, π x ∈ T.essential) ∧ ∀ x, x - π x ∈ T.bottom ⊔ T.circle) ∧
      ((∀ x, π' x ∈ T'.essential) ∧ ∀ x, x - π' x ∈ T'.bottom ⊔ T'.circle) ∧
      (∀ y, g y ∈ T.essential ∧ F.map (g y) = π' y) ∧
      (F.map ∘ₗ π) ∘ₗ d = d' ∘ₗ (F.map ∘ₗ π) ∧ g ∘ₗ d' = d ∘ₗ g ∧
      LinearMap.id - g ∘ₗ (F.map ∘ₗ π) = d ∘ₗ h + h ∘ₗ d ∧
      LinearMap.id - (F.map ∘ₗ π) ∘ₗ g = d' ∘ₗ h' + h' ∘ₗ d' := by
  obtain ⟨π, h, hπ, hid, hker, hπd, hh⟩ := T.exists_retraction
  obtain ⟨π', h', hπ', hid', hker', hπd', hh'⟩ := T'.exists_retraction
  let ρ₀ := F.map.domRestrict T.essential
  have hρ₀ : Function.Injective ρ₀ := fun x y e => Subtype.ext (F.injOn x.2 y.2 e)
  have hrange : LinearMap.range ρ₀ = T'.essential := by
    rw [range_domRestrict, F.map_essential]
  let e : T.essential ≃ₗ[R] T'.essential :=
    (LinearEquiv.ofInjective ρ₀ hρ₀).trans (LinearEquiv.ofEq _ _ hrange)
  let g := T.essential.subtype ∘ₗ e.symm.toLinearMap ∘ₗ π'.codRestrict T'.essential hπ'
  have hge : ∀ y, g y ∈ T.essential ∧ F.map (g y) = π' y := fun y => by
    refine ⟨(e.symm _).2, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨π' y, hπ' y⟩)
  refine ⟨π, π', g, h, h', ⟨hπ, hker⟩, ⟨hπ', hker'⟩, hge, ?_, ?_, ?_, ?_⟩ <;>
    refine LinearMap.ext fun v => ?_
  · show F.map (π (d v)) = d' (F.map (π v))
    rw [hπd, F.map_d (hπ v)]
  · refine F.injOn (hge _).1 (T.map_essential_le (Submodule.mem_map_of_mem (hge v).1)) ?_
    show F.map (g (d' v)) = F.map (d (g v))
    rw [(hge _).2, F.map_d (hge v).1, (hge _).2, hπd']
  · show v - g (F.map (π v)) = _
    have : g (F.map (π v)) = π v := F.injOn (hge _).1 (hπ v) (by
      rw [(hge _).2, hid' _ (F.map_mem _)])
    rw [this]
    exact hh v
  · show v - F.map (π (g v)) = _
    rw [hid _ (hge v).1, (hge v).2]
    exact hh' v

theorem bidegreePart_mem_sup {D : UnorientedDiagram}
    {X Y : Submodule R (KhovanovGenerator D → R)} (hX : ⨆ p, X ⊓ bracketChains R D p = X)
    (hY : ⨆ p, Y ⊓ bracketChains R D p = Y) (p : ℤ × ℤ) {v : KhovanovGenerator D → R}
    (hv : v ∈ X ⊔ Y) : bidegreePart p v ∈ X ⊔ Y := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  exact Submodule.add_mem_sup (bidegreePart_mem_of_homogeneous hX p hx)
    (bidegreePart_mem_of_homogeneous hY p hy)

/-- A retraction along homogeneous submodules keeps the bidegree. -/
theorem raisesBidegree_of_retraction {D : UnorientedDiagram}
    {X Y : Submodule R (KhovanovGenerator D → R)}
    {π : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D → R)}
    (hπ : ∀ x, π x ∈ X) (hker : ∀ x, x - π x ∈ Y)
    (hXY : Disjoint X Y) (hXp : ∀ p, ∀ x ∈ X, bidegreePart p x ∈ X)
    (hYp : ∀ p, ∀ y ∈ Y, bidegreePart p y ∈ Y) : RaisesBidegree R π 0 := by
  intro g
  set p := (g.bracketHeight, g.bracketDegree)
  have hg : bidegreePart p (Pi.single g (1 : R)) = Pi.single g 1 :=
    bidegreePart_of_mem (single_mem_supportedChains ⟨rfl, rfl⟩ 1)
  have h1 := hYp p _ (hker (Pi.single g 1))
  rw [map_sub, hg] at h1
  have h2 : π (Pi.single g 1) - bidegreePart p (π (Pi.single g 1)) ∈ Y := by
    have := Y.sub_mem h1 (hker (Pi.single g 1))
    rwa [sub_sub_sub_cancel_left] at this
  have h3 := Submodule.disjoint_def.1 hXY _ (X.sub_mem (hπ _) (hXp p _ (hπ _))) h2
  rw [add_zero, sub_eq_zero.1 h3]
  exact bidegreePart_mem p _

namespace ReidemeisterThreeData

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

include M in
/-- The retraction of each bracket onto its essential summand keeps the bidegree, and so does the
homotopy inverse of the map between those summands. -/
theorem exists_homotopyInverse (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    let d := bracketDifferential R D.toUnorientedDiagram 0 0
    let d' := bracketDifferential R D'.toUnorientedDiagram 0 0
    let T := M.blocks R hD
    let T' := M.slidBlocks R hD'
    let F := M.triangleTransfer R hD hD'
    ∃ (π : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
          (KhovanovGenerator D.toUnorientedDiagram → R))
      (π' : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
          (KhovanovGenerator D'.toUnorientedDiagram → R))
      (g : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
          (KhovanovGenerator D.toUnorientedDiagram → R)) (h : _) (h' : _),
      ((∀ x, π x ∈ T.essential) ∧ ∀ x, x - π x ∈ T.bottom ⊔ T.circle) ∧
      ((∀ x, π' x ∈ T'.essential) ∧ ∀ x, x - π' x ∈ T'.bottom ⊔ T'.circle) ∧
      (∀ y, g y ∈ T.essential ∧ F.map (g y) = π' y) ∧
      RaisesBidegree R (F.map ∘ₗ π) 0 ∧ RaisesBidegree R g 0 ∧
      (F.map ∘ₗ π) ∘ₗ d = d' ∘ₗ (F.map ∘ₗ π) ∧ g ∘ₗ d' = d ∘ₗ g ∧
      LinearMap.id - g ∘ₗ (F.map ∘ₗ π) = d ∘ₗ h + h ∘ₗ d ∧
      LinearMap.id - (F.map ∘ₗ π) ∘ₗ g = d' ∘ₗ h' + h' ∘ₗ d' := by
  intro d d' T₀ T₀' F₀
  set T := M.blocks R hD
  set T' := M.slidBlocks R hD'
  set F := M.triangleTransfer R hD hD'
  obtain ⟨π, π', g, h, h', ⟨hπ, hker⟩, ⟨hπ', hker'⟩, hge, hfd, hgd, hgf, hfg⟩ :=
    F.exists_homotopyInverse
  obtain ⟨h₁, h₂, h₃⟩ := M.isSubcomplex_blocks (R := R) hD hD'
  obtain ⟨h₁', h₂', h₃'⟩ := M.isSubcomplex_slidBlocks (R := R) hD hD'
  have hdeg : RaisesBidegree R π 0 := raisesBidegree_of_retraction hπ hker T.disjoint_essential
    (fun p x hx => bidegreePart_mem_of_homogeneous h₁.iSup_inf_eq p hx)
    fun p y hy => bidegreePart_mem_sup h₂.iSup_inf_eq h₃.iSup_inf_eq p hy
  have hdeg' : RaisesBidegree R π' 0 :=
    raisesBidegree_of_retraction hπ' hker' T'.disjoint_essential
      (fun p x hx => bidegreePart_mem_of_homogeneous h₁'.iSup_inf_eq p hx)
      fun p y hy => bidegreePart_mem_sup h₂'.iSup_inf_eq h₃'.iSup_inf_eq p hy
  have hρdeg : RaisesBidegree R F.map 0 :=
    M.transfer_map_eq (R := R) hD hD' ▸ M.raisesBidegree_transferMap hD hD'
  refine ⟨π, π', g, h, h', ⟨hπ, hker⟩, ⟨hπ', hker'⟩, hge,
    add_zero (0 : ℤ × ℤ) ▸ hdeg.comp hρdeg, fun y => ?_, hfd, hgd, hgf, hfg⟩
  -- the inverse map keeps the bidegree
  have hp := hdeg' y
  rw [add_zero] at hp
  rw [add_zero]
  set p := (y.bracketHeight, y.bracketDegree)
  have hg := (hge (Pi.single y 1))
  suffices bidegreePart p (g (Pi.single y 1)) = g (Pi.single y 1) from
    this ▸ bidegreePart_mem p _
  refine F.injOn (bidegreePart_mem_of_homogeneous h₁.iSup_inf_eq p hg.1) hg.1 ?_
  rw [← hρdeg.bidegreePart_apply, add_zero, hg.2, bidegreePart_of_mem hp]

include M in
/-- The brackets of the diagrams of a third Reidemeister move in standard position are homotopy
equivalent. -/
theorem bracketEquivalent (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    BracketEquivalent R D.toUnorientedDiagram D'.toUnorientedDiagram := by
  obtain ⟨π, π', g, h, h', -, -, -, hf, hg, hfd, hgd, hgf, hfg⟩ :=
    M.exists_homotopyInverse (R := R) hD hD'
  exact ⟨_, g, h, h', hf, (neg_zero (G := ℤ × ℤ)).symm ▸ hg, hfd, hgd, hgf, hfg⟩

end ReidemeisterThreeData

end Canon.LinkHomology
