import Canon.Other.Proofs.HigherCategory.SegalSpace.NFold
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power

/-!
# Invariance of Segal spaces under levelwise weak equivalences

A simplicial space with Kan levels that receives a levelwise weak equivalence from a (complete)
Segal space is one, and the same holds for `n`-fold Segal spaces.
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- A weak equivalence of Kan complexes restricts to one between a union of components and its
preimage. -/
theorem isWeakEquivalence_componentsLift {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    {f : X ⟶ Y} (hf : IsWeakEquivalence f) {S : Set (SSet.π₀ X)} {T : Set (SSet.π₀ Y)}
    (hS : ∀ c, c ∈ S ↔ SSet.mapπ₀ f c ∈ T) {a : (componentsSubcomplex X S : SSet) ⟶
      (componentsSubcomplex Y T : SSet)}
    (w : a ≫ (componentsSubcomplex Y T).ι = (componentsSubcomplex X S).ι ≫ f) :
    IsWeakEquivalence a := by
  have : Fibration (componentsSubcomplex Y T).ι := fibration_componentsSubcomplex_ι Y T
  refine IsWeakEquivalence.of_isPullback hf (p := (componentsSubcomplex Y T).ι)
    (c := (componentsSubcomplex X S).ι) ?_
  refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact congrArg (fun φ ↦ NatTrans.app φ l) w
  · rintro s t ⟨-, h⟩
    exact Subtype.ext h
  · intro y x h
    have hx : x ∈ (componentsSubcomplex X S).obj l := fun i ↦ by
      refine (hS _).2 ?_
      rw [SSet.mapπ₀_mk, NatTrans.naturality_apply]
      exact (show f.app l x = y.1 from h.symm).symm ▸ y.2 i
    refine ⟨⟨x, hx⟩, Subtype.ext ?_, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app w l) ⟨x, hx⟩).trans h.symm

namespace SimplicialSpace

variable {X Y : SimplicialSpace.{u}} {F : X ⟶ Y}

/-- A simplicial space with Kan levels that receives a levelwise weak equivalence from a Segal
space is a Segal space. -/
theorem IsSegalSpace.of_levelwise (hX : X.IsSegalSpace) (hF : IsLevelwiseWeakEquivalence F)
    (hY : ∀ a, SSet.KanComplex (Y.obj a)) : Y.IsSegalSpace := by
  refine ⟨hY, fun m l ↦ ?_⟩
  have := hX.isKan (op ⦋0⦌)
  have := hX.isKan (op ⦋m⦌)
  have := hX.isKan (op ⦋l⦌)
  have := hY (op ⦋0⦌)
  have := hY (op ⦋m⦌)
  have := hY (op ⦋l⦌)
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (F.naturality _) (F.naturality _)
    (F.naturality _) (F.naturality _) (hF (op ⦋m + l⦌)) (hF (op ⦋m⦌)) (hF (op ⦋l⦌))
    (hF (op ⦋0⦌))).1 (hX.segal m l)

/-- A levelwise weak equivalence reflects invertibility of edges. -/
theorem isInvertibleEdge_iff_of_levelwise (hF : IsLevelwiseWeakEquivalence F)
    {f : (X _⦋1⦌) _⦋0⦌} :
    Y.IsInvertibleEdge ((F.app _).app _ f) ↔
      ∃ g, SSet.π₀.mk g = SSet.π₀.mk f ∧ X.IsInvertibleEdge g := by
  have nat : ∀ {a b : SimplexCategory} (φ : a ⟶ b) (s : (X.obj (op b)) _⦋0⦌),
      (Y.map φ.op).app _ ((F.app _).app _ s) = (F.app _).app _ ((X.map φ.op).app _ s) :=
    fun φ s ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality φ.op) _) s).symm
  have inj : ∀ {a : SimplexCategoryᵒᵖ} {x y : (X.obj a) _⦋0⦌},
      SSet.π₀.mk ((F.app a).app _ x) = SSet.π₀.mk ((F.app a).app _ y) →
        SSet.π₀.mk x = SSet.π₀.mk y := fun {a x y} e ↦
    (hF a).bijective_mapπ₀.1 (by rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk])
  have lift : ∀ {a : SimplexCategoryᵒᵖ} (y : (Y.obj a) _⦋0⦌),
      ∃ x : (X.obj a) _⦋0⦌, SSet.π₀.mk ((F.app a).app _ x) = SSet.π₀.mk y := fun {a} y ↦ by
    obtain ⟨c, hc⟩ := (hF a).bijective_mapπ₀.2 (SSet.π₀.mk y)
    induction c with | mk x => exact ⟨x, by rwa [SSet.mapπ₀_mk] at hc⟩
  have tr : ∀ {a b : SimplexCategory} (φ : a ⟶ b) {u v : (Y.obj (op b)) _⦋0⦌},
      SSet.π₀.mk u = SSet.π₀.mk v →
        SSet.π₀.mk ((Y.map φ.op).app _ u) = SSet.π₀.mk ((Y.map φ.op).app _ v) :=
    fun {a b} φ {u v} e ↦ by
      simpa only [SSet.mapπ₀_mk] using congrArg (SSet.mapπ₀ (Y.map φ.op)) e
  constructor
  · rintro ⟨⟨s, z, hs, hz⟩, t, y, ht, hy⟩
    obtain ⟨s', hs'⟩ := lift s
    obtain ⟨t', ht'⟩ := lift t
    obtain ⟨z', hz'⟩ := lift z
    obtain ⟨y', hy'⟩ := lift y
    refine ⟨f, rfl, ⟨s', z', inj ?_, inj ?_⟩, t', y', inj ?_, inj ?_⟩ <;>
      simp only [SimplicialObject.δ_def, SimplicialObject.σ_def, ← nat] at hs hz ht hy ⊢
    · exact (tr _ hs').trans hs
    · exact (tr _ hs').trans (hz.trans (tr _ hz').symm)
    · exact (tr _ ht').trans ht
    · exact (tr _ ht').trans (hy.trans (tr _ hy').symm)
  · rintro ⟨g, hg, hg'⟩
    obtain ⟨⟨s, z, hs, hz⟩, t, y, ht, hy⟩ := hg'.map F
    have e : SSet.π₀.mk ((F.app _).app _ g) = SSet.π₀.mk ((F.app _).app _ f) := by
      simpa only [SSet.mapπ₀_mk] using congrArg (SSet.mapπ₀ (F.app (op ⦋1⦌))) hg
    exact ⟨⟨s, z, hs.trans e, hz⟩, t, y, ht.trans e, hy⟩

/-- Along a levelwise weak equivalence of simplicial spaces with Kan levels the map to the
invertible edges is a weak equivalence for one if and only if it is for the other. -/
theorem isWeakEquivalence_toInvertibleEdges_iff (hF : IsLevelwiseWeakEquivalence F)
    (hX : ∀ a, SSet.KanComplex (X.obj a)) (hY : ∀ a, SSet.KanComplex (Y.obj a)) :
    IsWeakEquivalence X.toInvertibleEdges ↔ IsWeakEquivalence Y.toInvertibleEdges := by
  have := hX (op ⦋1⦌)
  have := hY (op ⦋1⦌)
  let a : (X.invertibleEdges : SSet) ⟶ (Y.invertibleEdges : SSet) :=
    componentsLift _ (X.invertibleEdges.ι ≫ F.app _) fun x ↦ by
      obtain ⟨g, hg, hg'⟩ := π₀_mk_mem_of_componentsSubcomplex
        {c | ∃ f, SSet.π₀.mk f = c ∧ X.IsInvertibleEdge f} x
      refine ⟨_, ?_, hg'.map F⟩
      exact (by simpa only [SSet.mapπ₀_mk] using congrArg (SSet.mapπ₀ (F.app (op ⦋1⦌))) hg :
        SSet.π₀.mk ((F.app (op ⦋1⦌)).app _ g) = SSet.π₀.mk ((F.app (op ⦋1⦌)).app _
          ((componentsSubcomplex _ _).ι.app _ x)))
  have ha : IsWeakEquivalence a := by
    refine isWeakEquivalence_componentsLift (hF _) (fun c ↦ ?_) (componentsLift_ι _ _ _)
    induction c with | mk f => ?_
    rw [SSet.mapπ₀_mk]
    constructor
    · rintro ⟨g, hg, hg'⟩
      exact ⟨_, rfl, (isInvertibleEdge_iff_of_levelwise hF).2 ⟨g, hg, hg'⟩⟩
    · rintro ⟨g, hg, ⟨s, z, hs, hz⟩, t, y, ht, hy⟩
      exact (isInvertibleEdge_iff_of_levelwise hF).1
        ⟨⟨s, z, hs.trans hg, hz⟩, t, y, ht.trans hg, hy⟩
  have e : X.toInvertibleEdges ≫ a = F.app (op ⦋0⦌) ≫ Y.toInvertibleEdges := by
    rw [← cancel_mono Y.invertibleEdges.ι]
    exact F.naturality (SimplexCategory.σ 0).op
  rw [← IsWeakEquivalence.comp_iff_left ha, e, IsWeakEquivalence.comp_iff_right (hF _)]

/-- A simplicial space with Kan levels that receives a levelwise weak equivalence from a complete
Segal space is a complete Segal space. -/
theorem IsCompleteSegalSpace.of_levelwise (hX : X.IsCompleteSegalSpace)
    (hF : IsLevelwiseWeakEquivalence F) (hY : ∀ a, SSet.KanComplex (Y.obj a)) :
    Y.IsCompleteSegalSpace :=
  ⟨hX.toIsSegalSpace.of_levelwise hF hY,
    (isWeakEquivalence_toInvertibleEdges_iff hF hX.isKan hY).1 hX.complete⟩

/-- A simplicial space with Kan levels that maps by a levelwise weak equivalence to a Segal space
is a Segal space. -/
theorem IsSegalSpace.of_levelwise_target (hY : Y.IsSegalSpace)
    (hF : IsLevelwiseWeakEquivalence F) (hX : ∀ a, SSet.KanComplex (X.obj a)) :
    X.IsSegalSpace := by
  refine ⟨hX, fun m l ↦ ?_⟩
  have := hX (op ⦋0⦌)
  have := hX (op ⦋m⦌)
  have := hX (op ⦋l⦌)
  have := hY.isKan (op ⦋0⦌)
  have := hY.isKan (op ⦋m⦌)
  have := hY.isKan (op ⦋l⦌)
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (F.naturality _) (F.naturality _)
    (F.naturality _) (F.naturality _) (hF (op ⦋m + l⦌)) (hF (op ⦋m⦌)) (hF (op ⦋l⦌))
    (hF (op ⦋0⦌))).2 (hY.segal m l)

/-- A simplicial space with Kan levels that maps by a levelwise weak equivalence to a complete
Segal space is a complete Segal space. -/
theorem IsCompleteSegalSpace.of_levelwise_target (hY : Y.IsCompleteSegalSpace)
    (hF : IsLevelwiseWeakEquivalence F) (hX : ∀ a, SSet.KanComplex (X.obj a)) :
    X.IsCompleteSegalSpace :=
  ⟨hY.toIsSegalSpace.of_levelwise_target hF hX,
    (isWeakEquivalence_toInvertibleEdges_iff hF hX hY.isKan).2 hY.complete⟩

end SimplicialSpace

namespace MultiSimplicialSpace

variable {n : ℕ} {X Y : MultiSimplicialSpace.{u} n} {F : X ⟶ Y}

/-- A levelwise weak equivalence restricts to one in each direction. -/
theorem isLevelwiseWeakEquivalence_direction (hF : IsLevelwiseWeakEquivalence F) (i : Fin n)
    (k : MultiSimplex n) : IsLevelwiseWeakEquivalence (X := X.direction i k) (Y := Y.direction i k)
      (Functor.whiskerLeft _ F) :=
  fun _ ↦ hF _

/-- A multi-simplicial space with Kan levels that receives a levelwise weak equivalence from an
`n`-uple Segal space is one. -/
theorem IsNUpleSegalSpace.of_levelwise (hX : X.IsNUpleSegalSpace)
    (hF : IsLevelwiseWeakEquivalence F) (hY : ∀ k, SSet.KanComplex (Y.obj k)) :
    Y.IsNUpleSegalSpace :=
  ⟨hY, fun i k ↦ (hX.isSegal i k).of_levelwise (isLevelwiseWeakEquivalence_direction hF i k)
    fun _ ↦ hY _⟩

/-- A multi-simplicial space with Kan levels that receives a levelwise weak equivalence from an
`n`-fold Segal space is one. -/
theorem IsNFoldSegalSpace.of_levelwise (hX : X.IsNFoldSegalSpace)
    (hF : IsLevelwiseWeakEquivalence F) (hY : ∀ k, SSet.KanComplex (Y.obj k)) :
    Y.IsNFoldSegalSpace :=
  ⟨hX.toIsNUpleSegalSpace.of_levelwise hF hY, fun i k hk ↦
    (IsWeakEquivalence.comp_iff_right (hF _)).1
      (F.naturality (toZeroAbove i k).op ▸ (hX.essentiallyConstant i k hk).comp (hF _))⟩

/-- A multi-simplicial space with Kan levels that receives a levelwise weak equivalence from a
complete `n`-fold Segal space is one. -/
theorem IsCompleteNFoldSegalSpace.of_levelwise (hX : X.IsCompleteNFoldSegalSpace)
    (hF : IsLevelwiseWeakEquivalence F) (hY : ∀ k, SSet.KanComplex (Y.obj k)) :
    Y.IsCompleteNFoldSegalSpace :=
  ⟨hX.toIsNFoldSegalSpace.of_levelwise hF hY, fun i k hk ↦
    (hX.isComplete i k hk).of_levelwise (isLevelwiseWeakEquivalence_direction hF i k)
      fun _ ↦ hY _⟩

/-- A multi-simplicial space with Kan levels that maps by a levelwise weak equivalence to a
complete `n`-fold Segal space is one. -/
theorem IsCompleteNFoldSegalSpace.of_levelwise_target (hY : Y.IsCompleteNFoldSegalSpace)
    (hF : IsLevelwiseWeakEquivalence F) (hX : ∀ k, SSet.KanComplex (X.obj k)) :
    X.IsCompleteNFoldSegalSpace :=
  ⟨⟨⟨hX, fun i k ↦ (hY.isSegal i k).of_levelwise_target
      (isLevelwiseWeakEquivalence_direction hF i k) fun _ ↦ hX _⟩,
    fun i k hk ↦ (IsWeakEquivalence.comp_iff_left (hF _)).1
      (F.naturality (toZeroAbove i k).op ▸ (hF _).comp (hY.essentiallyConstant i k hk))⟩,
    fun i k hk ↦ (hY.isComplete i k hk).of_levelwise_target
      (isLevelwiseWeakEquivalence_direction hF i k) fun _ ↦ hX _⟩

end MultiSimplicialSpace

end Canon
