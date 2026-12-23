import Canon.AlgebraicGeometry.EtaleCohomology.Cycle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.Stalks

/-!
# Constructible sheaves on noetherian schemes

An abelian étale sheaf on a noetherian scheme is constructible if and only if every irreducible
closed subset has a nonempty open subset on which the sheaf is locally constant with finite stalks.

## Main results

* `WebsterWilliamson.SmallSite.isStratifiedConstructibleEtale_iff`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme TopologicalSpace

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

/-- In a noetherian space, a property of subsets that passes to smaller subsets and holds on a
nonempty open subset of every irreducible closed subset holds on the pieces of a finite partition
into locally closed subsets. -/
theorem exists_partition {α : Type*} [TopologicalSpace α] [NoetherianSpace α] {P : Set α → Prop}
    (mono : ∀ ⦃S T⦄, S ⊆ T → P T → P S)
    (h : ∀ Z, IsClosed Z → IsIrreducible Z → ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ P (Z ∩ U)) :
    ∃ (ι : Type) (_ : Finite ι) (S : ι → Set α), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      ⋃ i, S i = Set.univ ∧ ∀ i, IsLocallyClosed (S i) ∧ P (S i) := by
  let Q (Z : Set α) : Prop := ∃ (ι : Type) (_ : Finite ι) (S : ι → Set α),
    Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧ ⋃ i, S i = Z ∧ ∀ i, IsLocallyClosed (S i) ∧ P (S i)
  have union {S T : Set α} (hS : Q S) (hT : Q T) (h : Disjoint S T) : Q (S ∪ T) := by
    obtain ⟨ι, _, S, hS, rfl, hS'⟩ := hS
    obtain ⟨κ, _, T, hT, rfl, hT'⟩ := hT
    simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right] at h
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim S T, ?_, Set.iUnion_sumElim .., by simp [hS', hT']⟩
    rintro (i | i) (j | j) hij
    exacts [hS (by simpa using hij), h j i, (h i j).symm, hT (by simpa using hij)]
  have sdiff {S A : Set α} (hS : Q S) (hA : IsClosed A) : Q (S \ A) := by
    obtain ⟨ι, _, S, hS, rfl, hS'⟩ := hS
    exact ⟨ι, inferInstance, fun i ↦ S i \ A, fun i j hij ↦ (hS hij).mono sdiff_le sdiff_le,
      (Set.iUnion_sdiff _ _).symm, fun i ↦ ⟨(hS' i).1.inter hA.isOpen_compl.isLocallyClosed,
        mono sdiff_le (hS' i).2⟩⟩
  suffices ∀ Z : Closeds α, Q Z from this ⊤
  refine fun Z ↦ WellFoundedLT.induction (motive := fun Z : Closeds α ↦ Q Z) Z fun Z ih ↦ ?_
  by_cases hZ : IsPreirreducible (Z : Set α)
  · obtain hZ₀ | hZ₀ := (Z : Set α).eq_empty_or_nonempty
    · exact ⟨Empty, inferInstance, Empty.elim, fun i ↦ i.elim, by simp [hZ₀], fun i ↦ i.elim⟩
    · obtain ⟨U, hU, ⟨x, hx⟩, hP⟩ := h Z Z.isClosed ⟨hZ₀, hZ⟩
      rw [← Set.inter_union_sdiff (Z : Set α) U]
      refine union ⟨Unit, inferInstance, fun _ ↦ Z ∩ U, fun _ _ h ↦ (h rfl).elim,
        Set.iUnion_const _, fun _ ↦ ⟨Z.isClosed.isLocallyClosed.inter hU.isLocallyClosed, hP⟩⟩
        (ih ⟨Z \ U, Z.isClosed.sdiff hU⟩ ?_) Set.disjoint_sdiff_inter.symm
      exact lt_of_le_of_ne (fun _ h ↦ h.1) fun h ↦ (h.symm.le hx.1).2 hx.2
  · simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hZ
    obtain ⟨A, B, hA, hB, hAB, hA', hB'⟩ := hZ
    have hZ : (Z : Set α) = ↑Z ∩ A ∪ (↑Z ∩ B) \ A := by grind
    rw [hZ]
    refine union (ih ⟨Z ∩ A, Z.isClosed.inter hA⟩ ?_)
      (sdiff (ih ⟨Z ∩ B, Z.isClosed.inter hB⟩ ?_) hA) ?_
    · exact lt_of_le_of_ne (fun _ h ↦ h.1) fun h ↦ hA' fun x hx ↦ (h.symm.le hx).2
    · exact lt_of_le_of_ne (fun _ h ↦ h.1) fun h ↦ hB' fun x hx ↦ (h.symm.le hx).2
    · exact Set.disjoint_left.2 fun x hx h ↦ h.2 hx.2

variable {X : Scheme.{u}} {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {Z : Set X}

/-- Every locally closed subset of a scheme is the image of an immersion. -/
theorem exists_isImmersion_range_eq (hZ : IsLocallyClosed Z) :
    ∃ (Y : Scheme.{u}) (i : Y ⟶ X), IsImmersion i ∧ Set.range i = Z := by
  obtain ⟨U, C, hU, hC, rfl⟩ := hZ
  let U' : X.Opens := ⟨U, hU⟩
  let I := IdealSheafData.vanishingIdeal (X := U') ⟨U'.ι ⁻¹' C, hC.preimage U'.ι.continuous⟩
  refine ⟨I.subscheme, I.subschemeι ≫ U'.ι, inferInstance, ?_⟩
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, IdealSheafData.range_subschemeι,
    IdealSheafData.coe_support_vanishingIdeal]
  exact Subtype.image_preimage_coe U C

variable (F Z) in
/-- On a subset `Z`, an abelian étale sheaf is locally constant with finite stalks: every point of
`Z` has an étale neighbourhood with a finite group of sections, such that near every point over `Z`
every section is equal to exactly one section in this group. -/
def IsLocallyConstantOn : Prop :=
  ∀ x ∈ Z, ∃ (U : X.Etale) (V : AddSubgroup (F.obj.obj (op U))), x ∈ Set.range U.hom ∧ Finite V ∧
    IsBasisOver F Z V

theorem IsLocallyConstantOn.mono {Z' : Set X} (h : IsLocallyConstantOn F Z) (hZ : Z' ⊆ Z) :
    IsLocallyConstantOn F Z' := fun x hx ↦ by
  obtain ⟨U, V, hU, hV, h⟩ := h x (hZ hx)
  exact ⟨U, V, hU, hV, fun _ a d y hy ↦ h a d y (hZ hy)⟩

/-- The property only depends on the isomorphism class of the sheaf. -/
theorem IsLocallyConstantOn.of_iso {G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (e : F ≅ G)
    (h : IsLocallyConstantOn F Z) : IsLocallyConstantOn G Z := fun x hx ↦ by
  obtain ⟨U, V, hU, hV, h⟩ := h x hx
  let φ (T : X.Etale) : F.obj.obj (op T) ≃+ G.obj.obj (op T) :=
    (((sheafToPresheaf _ _).mapIso e).app (op T)).addCommGroupIsoToAddEquiv
  have hφ {T : X.Etale} (d : F.obj.obj (op T)) (y : T.left) :
      VanishesNear (φ T d) y ↔ VanishesNear d y :=
    ⟨fun h ↦ (φ T).symm_apply_apply d ▸ h.app e.inv, fun h ↦ h.app e.hom⟩
  refine ⟨U, V.map (φ U).toAddMonoidHom, hU,
    .of_surjective _ (AddMonoidHom.addSubgroupMap_surjective _ _), fun T a d y hy ↦ ?_⟩
  refine (existsUnique_map_iff (φ U) V (fun w ↦ VanishesNear (d - G.obj.map a.op w) y)
    (fun v ↦ VanishesNear ((φ T).symm d - F.obj.map a.op v) y) fun v ↦ ?_).2 (h a _ y hy)
  rw [← hφ, map_sub, AddEquiv.apply_symm_apply]
  exact Iff.of_eq (congrArg (fun s ↦ VanishesNear (d - s) y)
    (NatTrans.naturality_apply e.hom.hom a.op v).symm)

/-- An abelian étale sheaf on a noetherian scheme is constructible if and only if every irreducible
closed subset has a nonempty open subset on which the sheaf is locally constant with finite
stalks. -/
theorem isStratifiedConstructibleEtale_iff [NoetherianSpace X] :
    X.IsStratifiedConstructibleEtale F ↔ ∀ Z : Set X, IsClosed Z → IsIrreducible Z →
      ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ IsLocallyConstantOn F (Z ∩ U) := by
  constructor
  · rintro ⟨⟨ι, _, Y, i, hi, _, hd, hY, h⟩, hF⟩ Z hZ hZ'
    obtain ⟨ζ, hζ⟩ := QuasiSober.sober hZ' hZ
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 (hY.symm.subset (Set.mem_univ ζ))
    obtain ⟨U, C, hU, hC, hUC⟩ := (i t).isLocallyClosed_range
    have ht : ζ ∈ U ∩ C := hUC.subset ht
    refine ⟨U, hU, ⟨ζ, hζ.mem, ht.1⟩, IsLocallyConstantOn.mono (Z := Set.range (i t)) ?_
      fun x hx ↦ hUC.symm.subset ⟨hx.2, (hζ.mem_closed_set_iff hC).1 ht.2 hx.1⟩⟩
    rintro _ ⟨y, rfl⟩
    obtain ⟨R, hR, h⟩ := h t
    obtain ⟨W, f, hf, w, rfl⟩ := (ComplementaryLemmas.mem_smallEtaleTopology_iff _).1 hR y
    obtain ⟨M, ⟨e⟩⟩ := h f hf
    obtain ⟨C, hC⟩ := exists_isBasisOver_of_iso e
    let Ω := AlgebraicClosure (W.left.residueField w)
    let ω : Spec (.of Ω) ⟶ W.left :=
      Spec.map (CommRingCat.ofHom (algebraMap (W.left.residueField w) Ω)) ≫
        W.left.fromSpecResidueField w
    have := hC.finite ω (hF ⟨Ω, ω ≫ W.hom ≫ i t⟩)
    have hw : W.hom w = f.left w := congr($(MorphismProperty.Over.w f) w).symm
    exact hw ▸ exists_isBasisOver hC w
  · intro h
    obtain ⟨ι, _, S, hd, hS, h⟩ := exists_partition (fun _ _ h h' ↦ h'.mono h) h
    choose Y i hi hY using fun j ↦ exists_isImmersion_range_eq (h j).1
    refine ⟨⟨ι, inferInstance, Y, i, hi, fun _ _ ↦ inferInstance, fun s t hst ↦ ?_, ?_,
      fun t ↦ ?_⟩, fun x ↦ ?_⟩
    · exact (hd hst).mono (hY s).le (hY t).le
    · exact (Set.iUnion_congr hY).trans hS
    · let R : Sieve (Etale.mk (𝟙 (Y t))) :=
        { arrows W _ := ∃ C : AddSubgroup ((inverseImage (i t) F).obj.obj (op W)),
            IsBasisOver (inverseImage (i t) F) Set.univ C
          downward_closed := fun ⟨C, hC⟩ g ↦ ⟨_, hC.map g⟩ }
      refine ⟨R, (ComplementaryLemmas.mem_smallEtaleTopology_iff _).2 fun y ↦ ?_, fun W f ⟨C, hC⟩ ↦
        ⟨_, nonempty_constantSheaf_iso hC⟩⟩
      obtain ⟨U, V, ⟨z, hz⟩, -, hV⟩ := (h t).2 (i t y) ((hY t).subset ⟨y, rfl⟩)
      obtain ⟨p, -, hp⟩ := Pullback.exists_preimage_pullback (f := U.hom) (g := i t) z y hz
      exact ⟨(i t).etaleBaseChange.obj U, MorphismProperty.Over.homMk _ (Category.comp_id _),
        ⟨_, hV.pullSection (hY t).subset⟩, p, hp⟩
    · obtain ⟨t, ht⟩ := Set.mem_iUnion.1 (hS.symm.subset (Set.mem_univ (x.hom default)))
      obtain ⟨U, V, hU, _, hV⟩ := (h t).2 _ ht
      exact hV.finite_sheafFiber ht hU

end WebsterWilliamson.SmallSite
