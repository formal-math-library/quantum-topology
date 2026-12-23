import Canon.Lemmas.MainEquivalence.Families.SingleSections
import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites

/-!
# Factoring arrows of tuples of sections over one space

An arrow from a tuple of sections over one space to a single section is a universal arrow followed
by an arrow of sections, and the value of the arrow factors in the same way
(`exists_constantFactor`).
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A map of parts with one position at the same level keeps the position. -/
theorem toFinPtd_map_of_level {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ}
    {σ : ComposableArrows O n} {x y : SubOperation π σ} (f : x ⟶ y) (hx : x.leaves.card = 1)
    (hy : y.leaves.card = 1) (h : x.level = y.level) :
    (nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}).app (op ⦋1⦌) (nerve.edgeMk f).edge =
      NFin.{w}.σ 0 (NFin.pt 1) := by
  have key : ∀ {c c' : ℕ} (_ : c = 1) (_ : c' = 1) (g : FinPtd.of.{w} c ⟶ FinPtd.of c'),
      FinPtd.IsInert g → ComposableArrows.mk₁ g = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{w} 1)) := by
    rintro _ _ rfl rfl g hg
    refine congrArg ComposableArrows.mk₁ (funext fun (i : Fin 1) => ?_)
    obtain ⟨j, hj, -⟩ := hg (0 : Fin 1)
    obtain rfl := Subsingleton.elim (α := Fin 1) i j
    exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  refine Eq.trans ?_ ((key hx hy _ (isInert_leavesMap f h)).trans (nerve.σ₀_mk₀_eq _).symm)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {B E Z : SSet.{w}} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- The values of a section are coCartesian where the section is. -/
theorem isCoCartesianEdge_constantValues [Quasicategory B] (hp : IsCoCartesianFibration p) {n : ℕ}
    {σ : ComposableArrows FinPtd.{w} n} {s : partPoints (constantOperations Z) σ ⟶ E}
    (hs : IsCorrespondenceSection (constantOperations Z) (snd _ _ ≫ b) p σ s)
    (e : (nerve (SubOperation (𝟭 FinPtd.{w}) σ)).obj (op ⦋1⦌))
    (h : ∀ x, (pullback.fst (nerveMap (SubOperation.toOperation σ)) (constantOperations Z)).app
      (op ⦋1⦌) x = e → IsCoCartesianEdge p (s.app _ x)) :
    IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w}))
      ((constantValues hs).app (op ⦋1⦌) e) := by
  have := quasicategory_tensor_NFin B
  refine hp.isCoCartesianEdge_familiesProj _ fun k => ?_
  have hk := ConcreteCategory.congr_hom (NatTrans.congr_app (whiskerLeft_constantValues hs)
    (op ⦋1⦌)) ((Z.σ 0 k, e) : (Z ⊗ nerve (SubOperation (𝟭 FinPtd.{w}) σ) : SSet.{w}) _⦋1⦌)
  refine (congrArg (IsCoCartesianEdge p) hk).mpr (h _ ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
    constantParts Z σ ≫ _ = _) (op ⦋1⦌)) ((Z.σ 0 k, e) :
      (Z ⊗ nerve (SubOperation (𝟭 FinPtd.{w}) σ) : SSet.{w}) _⦋1⦌)

/-- The value of a face at a map of parts. -/
theorem constantValues_restrict_edgeMk {n m : ℕ} {σ : ComposableArrows FinPtd.{w} n}
    {s : partPoints (constantOperations Z) σ ⟶ E}
    (hs : IsCorrespondenceSection (constantOperations Z) (snd _ _ ≫ b) p σ s)
    (τ : Fin (m + 1) →o Fin (n + 1))
    {x y : SubOperation (𝟭 FinPtd.{w}) (σ.whiskerLeft τ.monotone.functor)} (f : x ⟶ y) :
    (constantValues (hs.restrict _ _ _ τ)).app (op ⦋1⦌) (nerve.edgeMk f).edge =
      (constantValues hs).app (op ⦋1⦌) (nerve.edgeMk ((SubOperation.restrict σ τ).map f)).edge := by
  rw [constantValues_restrict]
  refine congrArg ((constantValues hs).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  exact Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- The values of a triangle whose first side is coCartesian and whose last side is an edge of
single sections. -/
theorem exists_values_of_triangle [Quasicategory B] (hp : IsCoCartesianFibration p)
    (t : (constantFamily b p) _⦋2⦌)
    {m m' : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) _⦋0⦌} (d : Edge m m')
    (h₀ : (constantFamily b p).δ 0 t = (constantFamily.ofSections b p).app _ d.edge)
    (h₂ : ∀ x, IsCoCartesianEdge p (((constantFamily b p).δ 2 t).2.1.app (op ⦋1⦌) x))
    (c : Fin (t.1.obj 2).card) :
    ∃ u : Edge ((constantValues t.2.2).app (op ⦋0⦌)
        (nerveEquiv.symm (initialPart (π := 𝟭 FinPtd.{w}) (σ := t.1) c))) m.1,
      IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w})) u.edge ∧
      ∃ g : Edge ((constantValues t.2.2).app (op ⦋0⦌)
        (nerveEquiv.symm (initialPart (π := 𝟭 FinPtd.{w}) (σ := t.1) c))) m'.1,
        g.edge = (constantValues t.2.2).app (op ⦋1⦌) (nerve.edgeMk
          (initialPush (π := 𝟭 FinPtd.{w}) (σ := t.1) c ≫
            finalPush (π := 𝟭 FinPtd.{w}) (σ := t.1) c)).edge ∧
        Nonempty (Edge.CompStruct u (d.map (underlying _).ι) g) := by
  let V := constantValues t.2.2
  obtain ⟨c', hc', hu⟩ := exists_position_of_eq h₀ c
  have hf : V.app (op ⦋1⦌) (nerve.edgeMk (finalPush (π := 𝟭 FinPtd.{w}) (σ := t.1) c)).edge =
      d.edge.1 :=
    (constantValues_restrict_edgeMk t.2.2 (SimplexCategory.δ (n := 1) 0).toOrderHom
      (pushHom (π := 𝟭 FinPtd.{w}) (σ := ((constantFamily b p).δ 0 t).1) c)).symm.trans
        (constantValues_pushHom_of_eq h₀ c)
  have h₁₂ : (1 : Fin 3) ≤ 2 := by decide
  let B₁ : SubOperation (𝟭 FinPtd.{w}) t.1 := ⟨1, 1, 1, le_rfl, le_rfl, c'⟩
  let A₁ : SubOperation (𝟭 FinPtd.{w}) t.1 := ⟨0, 0, 1, le_rfl, Fin.zero_le _, c'⟩
  let f₁ : initialPart (π := 𝟭 FinPtd.{w}) (σ := t.1) c ⟶ A₁ := ⟨le_rfl, le_rfl, h₁₂, hc'⟩
  let f₂ : A₁ ⟶ B₁ := ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _ _⟩
  let g₂ : middlePart (π := 𝟭 FinPtd.{w}) (σ := t.1) c ⟶ B₁ := ⟨le_rfl, le_rfl, h₁₂, hc'⟩
  have hV₁ : IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w}))
      (V.app (op ⦋1⦌) (nerve.edgeMk f₁).edge) := by
    refine isCoCartesianEdge_constantValues hp t.2.2 _ fun x hx => t.2.2.2 x ?_
    exact (congrArg SubOperation.IsLevelEdge hx).mpr rfl
  have hV₂ : IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w}))
      (V.app (op ⦋1⦌) (nerve.edgeMk f₂).edge) := by
    have h := isCoCartesianEdge_constantValues hp ((constantFamily b p).δ 2 t).2.2
      (nerve.edgeMk (pushHom (π := 𝟭 FinPtd.{w}) (σ := ((constantFamily b p).δ 2 t).1) c')).edge
      fun x _ => h₂ x
    refine (congrArg (IsCoCartesianEdge _) ?_).mp h
    exact constantValues_restrict_edgeMk t.2.2 (SimplexCategory.δ (n := 1) 2).toOrderHom
      (pushHom (π := 𝟭 FinPtd.{w}) (σ := ((constantFamily b p).δ 2 t).1) c')
  have hV₃ : IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w}))
      (V.app (op ⦋1⦌) (nerve.edgeMk g₂).edge) := by
    refine isCoCartesianEdge_constantValues hp t.2.2 _ fun x hx => t.2.2.2 x ?_
    exact (congrArg SubOperation.IsLevelEdge hx).mpr rfl
  have := quasicategory_tensor_NFin B
  have hI : InnerFibration (coCartesianSectionsProj p (b ▷ NFin.{w})) :=
    innerFibration_familiesProj hp.1
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  obtain ⟨T₁⟩ := (nerve.nonempty_compStruct_iff f₁ f₂ (f₁ ≫ f₂)).2 rfl
  obtain ⟨T₂⟩ := (nerve.nonempty_compStruct_iff (initialPush c) g₂ (f₁ ≫ f₂)).2
    (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
  obtain ⟨T₃⟩ := (nerve.nonempty_compStruct_iff (initialPush (π := 𝟭 FinPtd.{w}) (σ := t.1) c)
    (finalPush (π := 𝟭 FinPtd.{w}) (σ := t.1) c) _).2 rfl
  have hlong : IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w}))
      (V.app (op ⦋1⦌) (nerve.edgeMk (f₁ ≫ f₂)).edge) := by
    refine (congrArg (IsCoCartesianEdge _) (T₁.map V).d₁).mp
      (IsCoCartesianEdge.long_of_triangle hI (T₁.map V).simplex ?_ ?_)
    · exact (congrArg (IsCoCartesianEdge _) (T₁.map V).d₂).mpr hV₁
    · exact (congrArg (IsCoCartesianEdge _) (T₁.map V).d₀).mpr hV₂
  have hfirst : IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w}))
      (V.app (op ⦋1⦌) (nerve.edgeMk (initialPush (π := 𝟭 FinPtd.{w}) (σ := t.1) c)).edge) := by
    refine (congrArg (IsCoCartesianEdge _) (T₂.map V).d₂).mp
      (Straightening.isCoCartesianEdge_first_of_quasicategory hI (T₂.map V).simplex
        (s := NFin.pt 1) ?_ ?_ ?_)
    · refine (congrArg _ (T₂.map V).d₀).trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (constantValues_proj t.2.2) (op ⦋1⦌))
        (nerve.edgeMk g₂).edge).trans (toFinPtd_map_of_level g₂ ?_ ?_ rfl)
      · exact Finset.card_eq_one.2 ⟨c', Finset.eq_singleton_iff_unique_mem.2
          ⟨SubOperation.mem_leaves.2 hc', fun a _ => hu a⟩⟩
      · exact Finset.card_eq_one.2 ⟨c', Finset.eq_singleton_iff_unique_mem.2
          ⟨SubOperation.mem_leaves.2 (positionMap_map_self _ _), fun a _ => hu a⟩⟩
    · exact (congrArg (IsCoCartesianEdge _) (T₂.map V).d₀).mpr hV₃
    · exact (congrArg (IsCoCartesianEdge _) (T₂.map V).d₁).mpr hlong
  let eF := (nerve.edgeMk (finalPush (π := 𝟭 FinPtd.{w}) (σ := t.1) c)).map V
  have hm : V.app (op ⦋0⦌) (nerveEquiv.symm (middlePart (π := 𝟭 FinPtd.{w}) (σ := t.1) c)) = m.1 :=
    eF.src_eq.symm.trans ((congrArg _ hf).trans (congrArg Subtype.val d.src_eq))
  have hm' : (sectionsOn p b).δ 0 eF.edge = m'.1 :=
    (congrArg _ hf).trans (congrArg Subtype.val d.tgt_eq)
  let eI := (nerve.edgeMk (initialPush (π := 𝟭 FinPtd.{w}) (σ := t.1) c)).map V
  let eL := (nerve.edgeMk (initialPush (π := 𝟭 FinPtd.{w}) (σ := t.1) c ≫
    finalPush (π := 𝟭 FinPtd.{w}) (σ := t.1) c)).map V
  refine ⟨Edge.mk eI.edge eI.src_eq (eI.tgt_eq.trans hm), hfirst,
    Edge.mk eL.edge eL.src_eq (eL.tgt_eq.trans (eF.tgt_eq.symm.trans hm')), rfl,
    ⟨Edge.CompStruct.mk (T₃.map V).simplex (T₃.map V).d₂ ((T₃.map V).d₀.trans hf) (T₃.map V).d₁⟩⟩

/-- The value of the long edge of a triangle. -/
theorem constantValues_long {t : (constantFamily b p) _⦋2⦌} {X : (constantFamily b p) _⦋1⦌}
    (hX : (constantFamily b p).δ 1 t = X) (c : Fin (X.1.obj 1).card) :
    ∃ c' : Fin (t.1.obj 2).card, (constantValues X.2.2).app (op ⦋1⦌)
        (nerve.edgeMk (pushHom (π := 𝟭 FinPtd.{w}) (σ := X.1) c)).edge =
      (constantValues t.2.2).app (op ⦋1⦌) (nerve.edgeMk
        (initialPush (π := 𝟭 FinPtd.{w}) (σ := t.1) c' ≫
          finalPush (π := 𝟭 FinPtd.{w}) (σ := t.1) c')).edge := by
  subst hX
  exact ⟨c, constantValues_restrict_edgeMk t.2.2 (SimplexCategory.δ (n := 1) 1).toOrderHom
    (pushHom (π := 𝟭 FinPtd.{w}) (σ := ((constantFamily b p).δ 1 t).1) c)⟩

variable [Quasicategory B]

/-- Objects over one space have universal edges whose sections are coCartesian throughout. -/
theorem exists_constant_coCartesian (hb : leftFibrations b) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) (r : (constantFamily b p) _⦋1⦌) :
    ∃ e : (constantFamily b p) _⦋1⦌, (constantFamily b p).δ 1 e = (constantFamily b p).δ 1 r ∧
      (constantFamily.proj b p).app _ e = (constantFamily.proj b p).app _ r ∧
      IsCoCartesianEdge (constantFamily.proj b p) e ∧
        ∀ x, IsCoCartesianEdge p (e.2.1.app (op ⦋1⦌) x) := by
  have := quasicategory_tensor_NFin B
  have hW := leftFibrations_constantOperations hb
  have hO : LiftsAlongOutputs (constantOperations Z) (snd _ _ ≫ b) := fun _ θ _ =>
    liftsBackwardsAlong_constantOperations (fun _ => True) θ fun _ => trivial
  obtain ⟨F, hFp, hFM, hF₀⟩ := exists_coCartesian_section hW hO hp hpart r.1
    ((constantFamily b p).δ 1 r).2.2
  exact ⟨⟨r.1, F, hFp, fun x _ => hFM x⟩, congrArg (Sigma.mk _) (Subtype.ext hF₀), rfl,
    isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW hp hpart)
      (extendsFromEdge_of_coCartesian hW hO hp hpart (e := ⟨r.1, F, hFp, fun x _ => hFM x⟩) hFM),
    hFM⟩

omit [Quasicategory B] in
/-- An equivalence reaches every edge between its values, up to homotopy. -/
theorem exists_edge_map_eq {X Y : SSet.{w}} {G : X ⟶ Y} (hG : IsEquivalence G) {a a' : X _⦋0⦌}
    (e : Edge (G.app _ a) (G.app _ a')) : ∃ d : Edge a a',
      HomotopyCategory.homMk (d.map G).toTruncated = HomotopyCategory.homMk e.toTruncated := by
  have := hG.1
  have : (mapHomotopyCategory ((truncation 2).map G)).IsEquivalence :=
    isEquivalence_hoFunctor_map hG
  obtain ⟨f, hf⟩ := (mapHomotopyCategory ((truncation 2).map G)).map_surjective
    (X := (HomotopyCategory.mk a : ((truncation 2).obj X).HomotopyCategory))
    (Y := (HomotopyCategory.mk a' : ((truncation 2).obj X).HomotopyCategory))
    (HomotopyCategory.homMk e.toTruncated)
  obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq f
  exact ⟨d, hf⟩

/-- Edges in one position between single sections are those of edges of sections, up to homotopy. -/
theorem exists_ofSections_edge (hb : leftFibrations b) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p)
    {m m' : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}
    (e : Edge ((constantFamily.ofSections b p).app _ m) ((constantFamily.ofSections b p).app _ m'))
    (he : (constantFamily.proj b p).app _ e.edge = NFin.{w}.σ 0 (NFin.pt 1)) :
    ∃ d : Edge m m', HomotopyCategory.homMk (d.map (constantFamily.ofSections b p)).toTruncated =
      HomotopyCategory.homMk e.toTruncated := by
  obtain ⟨T, hT, -, -, hone⟩ := exists_constantTuples hp hpart
  have hG := isEquivalence_underlyingMap_of_ofSections hb hp hpart (hT b) (hone b)
  obtain ⟨G, hG', hGι⟩ : ∃ G : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) ⟶
      (underlying (constantFamily.proj b p) : SSet.{w}), IsEquivalence G ∧
        G ≫ (underlying (constantFamily.proj b p)).ι = constantFamily.ofSections b p :=
    ⟨_, hG, (underlyingMap_ι (T b) (hT b)).trans (hone b)⟩
  have hmem : e.edge ∈ (underlying (constantFamily.proj b p)).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, he.symm⟩
  generalize constantFamily.ofSections b p = J at *
  subst hGι
  let e' : Edge (G.app _ m) (G.app _ m') := Edge.mk ⟨e.edge, hmem⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  obtain ⟨d, hd⟩ := exists_edge_map_eq hG' e'
  refine ⟨d, ?_⟩
  exact congrArg (mapHomotopyCategory ((truncation 2).map (Subcomplex.ι _))).map hd

/-- **Arrows of tuples over one space to a single section** factor by a universal arrow and an arrow
of sections, and so do their values. -/
theorem exists_constantFactor (hb : leftFibrations b) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) {x : (constantFamily b p) _⦋0⦌}
    {m' : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}
    (r : Edge x ((constantFamily.ofSections b p).app _ m')) (c : Fin (r.edge.1.obj 1).card) :
    ∃ (m : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) _⦋0⦌)
      (θ : Edge x ((constantFamily.ofSections b p).app _ m)) (d : Edge m m'),
      (constantFamily.proj b p).app _ θ.edge = (constantFamily.proj b p).app _ r.edge ∧
      IsCoCartesianEdge (constantFamily.proj b p) θ.edge ∧
      Nonempty (Edge.CompStruct θ (d.map (constantFamily.ofSections b p)) r) ∧
      ∃ (y : (sectionsOn p b) _⦋0⦌) (u : Edge y m.1) (g : Edge y m'.1),
        IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w})) u.edge ∧
        g.edge = (constantValues r.edge.2.2).app (op ⦋1⦌)
          (nerve.edgeMk (pushHom (π := 𝟭 FinPtd.{w}) (σ := r.edge.1) c)).edge ∧
        Nonempty (Edge.CompStruct u (d.map (underlying _).ι) g) := by
  have hD := (isSymmetricMonoidal_constantFamily hb hp hpart).isCoCartesianFibration
  obtain ⟨e, he₁, hep, he, heM⟩ := exists_constant_coCartesian hb hp hpart r.edge
  obtain ⟨t, ht₂, ht₁, htp⟩ := he.exists_two_simplex r.edge he₁.symm
    (NFin.{w}.σ 1 ((constantFamily.proj b p).app _ r.edge))
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) _).trans hep.symm)
    (δ_comp_σ_self_apply (i := (1 : Fin 2)) _)
  have hone : ∀ v, (constantFamily.proj b p).app _ ((constantFamily.ofSections b p).app _ v) =
      NFin.pt.{w} 1 := fun v => rfl
  have hr₀ : NFin.{w}.δ 0 ((constantFamily.proj b p).app _ r.edge) = NFin.pt 1 :=
    (δ_naturality_apply _ _ _).symm.trans ((congrArg _ r.tgt_eq).trans (hone m'))
  obtain ⟨m, hm⟩ := exists_ofSections_of_proj ((constantFamily b p).δ 0 e)
    ((δ_naturality_apply _ _ _).trans ((congrArg _ hep).trans hr₀))
  let θ : Edge x ((constantFamily.ofSections b p).app _ m) := Edge.mk e (he₁.trans r.src_eq) hm.symm
  let d₀ : Edge ((constantFamily.ofSections b p).app _ m)
      ((constantFamily.ofSections b p).app _ m') := Edge.mk ((constantFamily b p).δ 0 t)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).symm.trans
      ((congrArg _ ht₂).trans hm.symm))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) t).trans ((congrArg _ ht₁).trans r.tgt_eq))
  obtain ⟨d, hd⟩ := exists_ofSections_edge hb hp hpart d₀ (by
    refine (δ_naturality_apply _ _ _).trans ((congrArg _ htp).trans ?_)
    exact (δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
      (congrArg _ hr₀))
  have := hD.1
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have : Quasicategory (constantFamily b p) :=
    quasicategory_of_innerFibration (constantFamily.proj b p)
  have hc₀ : Nonempty (Edge.CompStruct θ d₀ r) := ⟨Edge.CompStruct.mk t ht₂ rfl ht₁⟩
  obtain ⟨T⟩ := (TwoCells.nonempty_compStruct_iff θ (d.map (constantFamily.ofSections b p)) r).2
    ((congrArg (HomotopyCategory.homMk θ.toTruncated ≫ ·) hd).trans
      ((TwoCells.nonempty_compStruct_iff θ d₀ r).1 hc₀))
  obtain ⟨c', hc'⟩ := constantValues_long T.d₁ c
  have heM' : ∀ X, X = e → ∀ y, IsCoCartesianEdge p (X.2.1.app (op ⦋1⦌) y) := by
    rintro _ rfl
    exact heM
  obtain ⟨u, hu, g, hg, hT⟩ := exists_values_of_triangle hp T.simplex d T.d₀ (heM' _ T.d₂) c'
  exact ⟨m, θ, d, hep, he, ⟨T⟩, _, u, g, hu, hg.trans hc'.symm, hT⟩

end SatakeTheory.MainEquivalence
