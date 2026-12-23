import Canon.Lemmas.ComparisonTheorems.TCPresentation.FirstPower.Points
import Canon.Lemmas.FurtherTheory.GammaSectionsEvaluation
import Canon.Lemmas.HigherCat.AlgUpleTruthValues
import Canon.Lemmas.InfinityCat.DisjointCopies
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyDiagrams
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.TrivialAlgebras

/-!
# The delooping of a symmetric monoidal infinity-category as algebras

The sections of a symmetric monoidal infinity-category over the pointed maps out of `⟨k⟩` give
composite algebras of the shape `[k]`, all of whose edges are coCartesian, naturally in `k`: the
value at a word is the value at the pointed map that the word gives.

## Main definitions and results

* `Supplements.toAlgebras`: the algebra of a section.
* `Supplements.toAlgebras_naturality`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat
open ComparisonTheorems.TCPresentation (gammaVertex)

noncomputable section

namespace Supplements

/-- A map of simplices, as a map of shapes with one direction. -/
abbrev lineMap {k l : SimplexCategory} (f : k ⟶ l) :
    DeltaN.of.{u} (fun _ : Fin 1 => k) ⟶ DeltaN.of fun _ => l :=
  (DeltaN.lift.{u} 1).map fun _ => f

/-- The numbers `1, …, k` as the cells of the shape `[k]`. -/
def numberedCells (k : SimplexCategory) :
    FinPtd.ofGamma.{u}.obj (SegalGamma.ofSimplex.obj (op k)) ⟶
      FinPtd.smash.{u}.obj (FinPtd.ofGamma.obj ((1 : ℕ) : SegalGamma),
        (DeltaN.cut.{u} 1).obj (op (DeltaN.of.{u} fun _ : Fin 1 => k))) :=
  fun j : Fin k.len =>
    some (finProdFinEquiv ((0 : Fin 1), DeltaN.cellEquiv (fun _ => k) fun _ => j))

/-- The numbering of the cells is natural. -/
theorem numberedCells_naturality {k l : SimplexCategory} (f : k ⟶ l) :
    FinPtd.ofGamma.{u}.map (SegalGamma.ofSimplex.map f.op) ≫ numberedCells k =
      numberedCells l ≫ FinPtd.smash.{u}.map
        ((𝟙 _, (DeltaN.cut.{u} 1).map (lineMap.{u} f).op) : (_, _) ⟶ (_, _)) := by
  funext (j : Fin l.len)
  let c : DeltaN.Cell fun _ : Fin 1 => l := fun _ => j
  let g : Option (Fin k.len) := if h : cutIndex f.toOrderHom j.succ = 0 then none else
    some ((cutIndex f.toOrderHom j.succ).pred h)
  have h₁ : DeltaN.cutCell (lineMap.{u} f) c = g.map fun i _ => i := by
    by_cases h : cutIndex f.toOrderHom j.succ = 0
    · have hg : g = none := dif_pos h
      exact (dif_neg fun h' => h' 0 h).trans (congrArg (Option.map _) hg).symm
    · have hg : g = some ((cutIndex f.toOrderHom j.succ).pred h) := dif_neg h
      rw [hg]
      exact dif_pos fun _ => h
  change g.bind _ = ((some (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 1),
    DeltaN.cellEquiv (fun _ => l) c))).1).bind fun x =>
      ((DeltaN.cutCell (lineMap.{u} f) ((DeltaN.cellEquiv (fun _ => l)).symm
        (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 1),
    DeltaN.cellEquiv (fun _ => l) c))).2)).map _).map fun y => finProdFinEquiv (x, y))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, h₁]
  cases g <;> rfl

/-- A map from `⟨1⟩` and a word in the shape `[k]` give a map from `⟨k⟩`. -/
def wordMaps (k : SimplexCategory) :
    Under (FinPtd.ofGamma.{u}.obj ((1 : ℕ) : SegalGamma)) ×
        (Over (DeltaN.of.{u} fun _ : Fin 1 => k))ᵒᵖ ⥤
      Under (FinPtd.ofGamma.{u}.obj (SegalGamma.ofSimplex.obj (op k))) :=
  Functor.toUnder ((Under.forget _).prod ((Over.forget _).op ⋙ DeltaN.cut.{u} 1) ⋙ FinPtd.smash) _
    (fun x => numberedCells k ≫ FinPtd.smash.{u}.map
      ((x.1.hom, (DeltaN.cut.{u} 1).map x.2.unop.hom.op) : (_, _) ⟶ (_, _))) fun {x y} g => by
    refine (Category.assoc _ _ _).trans (congrArg (numberedCells k ≫ ·)
      ((FinPtd.smash.{u}.map_comp _ _).symm.trans (congrArg FinPtd.smash.{u}.map (Prod.ext ?_ ?_))))
    · exact Under.w g.1
    · exact ((DeltaN.cut.{u} 1).map_comp _ _).symm.trans
        (congrArg (fun t => (DeltaN.cut.{u} 1).map (Quiver.Hom.op t)) (Over.w g.2.unop))

/-- The maps from `⟨k⟩` given by words are natural in the shape. -/
theorem wordMaps_naturality {k l : SimplexCategory} (f : k ⟶ l) :
    Functor.prod (𝟭 _) (Over.map (lineMap.{u} f)).op ⋙ wordMaps l =
      wordMaps k ⋙ Under.map (FinPtd.ofGamma.{u}.map (SegalGamma.ofSimplex.map f.op)) := by
  have key (x : Under (FinPtd.ofGamma.{u}.obj ((1 : ℕ) : SegalGamma)) ×
      (Over (DeltaN.of.{u} fun _ : Fin 1 => k))ᵒᵖ) :
      numberedCells l ≫ FinPtd.smash.{u}.map ((x.1.hom, (DeltaN.cut.{u} 1).map
        (x.2.unop.hom ≫ lineMap.{u} f).op) : (_, _) ⟶ (_, _)) =
        FinPtd.ofGamma.{u}.map (SegalGamma.ofSimplex.map f.op) ≫ numberedCells k ≫
          FinPtd.smash.{u}.map ((x.1.hom, (DeltaN.cut.{u} 1).map x.2.unop.hom.op) :
            (_, _) ⟶ (_, _)) := by
    rw [← Category.assoc, numberedCells_naturality, Category.assoc]
    refine congrArg (numberedCells l ≫ ·) (Eq.trans ?_ (FinPtd.smash.{u}.map_comp _ _))
    exact congrArg FinPtd.smash.{u}.map (Prod.ext (Category.id_comp x.1.hom).symm
      ((DeltaN.cut.{u} 1).map_comp (lineMap.{u} f).op x.2.unop.hom.op))
  have e : ∀ {A X Y : FinPtd.{u}} {a a' : A ⟶ X} {b b' : A ⟶ Y} (_ : a = a') (_ : b = b')
      (r : X ⟶ Y) (h : a ≫ r = b) (h' : a' ≫ r = b'),
      HEq (Under.homMk r h : Under.mk a ⟶ Under.mk b)
        (Under.homMk r h' : Under.mk a' ⟶ Under.mk b') := by
    rintro A X Y a _ b _ rfl rfl r h h'
    rfl
  exact CategoryTheory.Functor.hext (fun x => congrArg Under.mk (key x)) fun x y g =>
    e (key x) (key y) _ (Under.w ((Functor.prod (𝟭 _) (Over.map (lineMap.{u} f)).op ⋙
      wordMaps l).map g)) (Under.w ((wordMaps k ⋙
        Under.map (FinPtd.ofGamma.{u}.map (SegalGamma.ofSimplex.map f.op))).map g))

/-- The identities give the identity of `⟨1⟩`. -/
theorem wordMaps_obj_id : (wordMaps.{u} ⦋1⦌).obj (Under.mk (𝟙 _), op (Over.mk (𝟙 _))) =
    Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj ((1 : ℕ) : SegalGamma))) := by
  have key : ∀ {b : FinPtd.{u}} (_ : b = FinPtd.of 1) (f : FinPtd.of.{u} 1 ⟶ b),
      f (0 : Fin 1) ≠ none → Under.mk f = Under.mk (𝟙 (FinPtd.of.{u} 1)) := by
    rintro _ rfl f hf
    refine congrArg Under.mk (funext fun i : Fin 1 => ?_)
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hf
    exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  have hc : (DeltaN.cut.{u} 1).map (𝟙 (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)).op = 𝟙 _ :=
    (DeltaN.cut.{u} 1).map_id (op _)
  have h : numberedCells.{u} ⦋1⦌ ≫ FinPtd.smash.{u}.map ((𝟙 _, (DeltaN.cut.{u} 1).map
      (𝟙 (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)).op) : (_, _) ⟶ (_, _)) = numberedCells ⦋1⦌ := by
    rw [hc]
    exact (congrArg (numberedCells ⦋1⦌ ≫ ·) (FinPtd.smash.{u}.map_id (_, _))).trans
      (Category.comp_id _)
  exact (congrArg Under.mk h).trans (key rfl _ (Option.some_ne_none _))

/-- The map of nerves. -/
def wordMap (k : SimplexCategory) :
    gammaUnder.{u}.obj (op ((1 : ℕ) : SegalGamma)) ⊗ NDelta.over.{u} (fun _ : Fin 1 => k) ⟶
      gammaUnder.{u}.obj (op (SegalGamma.ofSimplex.obj (op k))) :=
  nerveProd _ _ ≫ nerveMap (wordMaps k)

/-- The identities go to the identity of `⟨1⟩`. -/
theorem wordMap_app_id : (wordMap.{u} ⦋1⦌).app (op ⦋0⦌)
    (gammaVertex (𝟙 _), nerveEquiv.symm (op (Over.mk (𝟙 _)))) =
      FurtherTheory.identityArrow ((1 : ℕ) : SegalGamma) :=
  Eq.trans (b := nerveEquiv.symm ((wordMaps.{u} ⦋1⦌).obj (Under.mk (𝟙 _), op (Over.mk (𝟙 _)))))
    (ComposableArrows.ext₀ rfl) (congrArg nerveEquiv.symm wordMaps_obj_id)

/-- The map of nerves lies over the sets of cells. -/
theorem wordMap_comp_gammaUnderForget (k : SimplexCategory) :
    wordMap.{u} k ≫ gammaUnderForget _ =
      _ ◁ NDelta.overProj.{u} _ ≫ gammaBase.{u} 1 (1 : ℕ) := rfl

section Restrict

variable {K L J T B X : SSet.{u}} {q : X ⟶ B} {b : J ⟶ B} {c : K ⊗ T ⟶ B} {g : K ⊗ L ⟶ J}
  {l : L ⟶ T}

/-- The coCartesian sections over `b`. -/
abbrev coCartesianSectionsOver (q : X ⟶ B) (b : J ⟶ B)
    : ((ihom J).obj X ⊗ 𝟙_ SSet.{u}).Subcomplex :=
  coCartesianSections q (fst J (𝟙_ SSet.{u}) ≫ b)

/-- The values of a coCartesian section. -/
abbrev sectionValues (q : X ⟶ B) (b : J ⟶ B) : J ⊗ (coCartesianSectionsOver q b : SSet.{u}) ⟶ X :=
  MonoidalClosed.uncurry ((coCartesianSectionsOver q b).ι ≫ fst _ _)

/-- CoCartesian sections over `b` restrict to families of coCartesian sections. -/
theorem exists_restrictSections (w : g ≫ b = K ◁ l ≫ c) :
    ∃ h : L ⊗ (coCartesianSectionsOver q b : SSet.{u}) ⟶ (coCartesianSections q c : SSet.{u}),
      MonoidalClosed.uncurry (h ≫ (coCartesianSections q c).ι ≫ fst _ _) =
        (α_ _ _ _).inv ≫ g ▷ _ ≫ sectionValues q b ∧
      h ≫ (coCartesianSections q c).ι ≫ snd _ _ = fst _ _ ≫ l := by
  refine exists_hom_coCartesianSections _ _ ?_ fun e y => ?_
  · have h := uncurry_coCartesianSections_comp (𝟙 (coCartesianSectionsOver q b : SSet.{u}))
    rw [Category.id_comp, Category.id_comp, whiskerLeft_fst_assoc] at h
    have h' : (α_ K L (coCartesianSectionsOver q b : SSet.{u})).inv ≫ fst _ _ = K ◁ fst _ _ := by
      ext1 <;> simp
    rw [Category.assoc, Category.assoc, h, whiskerRight_fst_assoc, w, reassoc_of% h',
      ← MonoidalCategory.whiskerLeft_comp_assoc]
  · have h := isCoCartesianEdge_uncurry_coCartesianSections
      (𝟙 (coCartesianSectionsOver q b : SSet.{u}))
      (g.app _ (e, L.σ 0 y.1)) y.2
    exact h

/-- Restriction of coCartesian sections over `b` to families of coCartesian sections. -/
def restrictSections (w : g ≫ b = K ◁ l ≫ c) :
    L ⊗ (coCartesianSectionsOver q b : SSet.{u}) ⟶ (coCartesianSections q c : SSet.{u}) :=
  (exists_restrictSections w).choose

/-- The values of restricted sections. -/
theorem restrictSections_values (w : g ≫ b = K ◁ l ≫ c) :
    MonoidalClosed.uncurry (restrictSections (q := q) w ≫ (coCartesianSections q c).ι ≫ fst _ _) =
      (α_ _ _ _).inv ≫ g ▷ _ ≫ sectionValues q b :=
  (exists_restrictSections w).choose_spec.1

/-- The restricted sections lie over the parameters. -/
theorem restrictSections_proj (w : g ≫ b = K ◁ l ≫ c) :
    restrictSections (q := q) w ≫ (coCartesianSections q c).ι ≫ snd _ _ = fst _ _ ≫ l :=
  (exists_restrictSections w).choose_spec.2

/-- Restriction commutes with restriction. -/
theorem restrictSections_naturality {J' L' : SSet.{u}} {b' : J' ⟶ B} {g' : K ⊗ L' ⟶ J'}
    {l' : L' ⟶ T}
    (w : g ≫ b = K ◁ l ≫ c) (w' : g' ≫ b' = K ◁ l' ≫ c) {a : J' ⟶ J} {r : L' ⟶ L}
    (hr : r ≫ l = l') (ha : K ◁ r ≫ g = g' ≫ a)
    {R : (coCartesianSectionsOver q b : SSet.{u}) ⟶ (coCartesianSectionsOver q b' : SSet.{u})}
    (hR : J' ◁ R ≫ sectionValues q b' = a ▷ _ ≫ sectionValues q b) :
    L' ◁ R ≫ restrictSections w' = r ▷ _ ≫ restrictSections w := by
  refine coCartesianSections_hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, MonoidalClosed.uncurry_natural_left (L' ◁ R),
      MonoidalClosed.uncurry_natural_left (r ▷ _), restrictSections_values,
      restrictSections_values, associator_inv_naturality_right_assoc, whisker_exchange_assoc, hR,
      ← comp_whiskerRight_assoc, ← ha, associator_inv_naturality_middle_assoc,
      comp_whiskerRight_assoc]
  · rw [Category.assoc, Category.assoc, restrictSections_proj, restrictSections_proj,
      whiskerLeft_fst_assoc, whiskerRight_fst_assoc, hr]

end Restrict

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

section

variable {I : Fin 1 → SimplexCategory} {J : SSet.{u}} {b : J ⟶ NFin.{u}}
  {g : gammaUnder.{u}.obj (op ((1 : ℕ) : SegalGamma)) ⊗ NDelta.over.{u} I ⟶ J}
  (w : g ≫ b = _ ◁ NDelta.overProj I ≫ gammaBase.{u} 1 (1 : ℕ))

/-- The family of algebras. -/
def sectionFamily : NDelta.over.{u} I ⊗ (coCartesianSectionsOver q b : SSet.{u}) ⟶
    (deltaPower q 1 (1 : ℕ) : SSet.{u}) :=
  restrictSections w

/-- The algebras lie over the words. -/
theorem sectionFamily_proj :
    sectionFamily (q := q) w ≫ deltaPower.proj q 1 (1 : ℕ) = fst _ _ ≫ NDelta.overProj I :=
  restrictSections_proj w

/-- The values of the algebras of a family at the identity of `⟨1⟩`. -/
theorem sectionFamily_comp_value :
    sectionFamily (q := q) w ≫ powerValue q 1 =
      lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 _) ≫ (α_ _ _ _).inv ≫ g ▷ _ ≫
        sectionValues q b := by
  rw [powerValue, comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left]
  exact congrArg (lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 _) ≫ ·) (restrictSections_values w)

/-- The edges of the algebras of a family are coCartesian. -/
theorem isCoCartesianEdge_sectionFamily (hq : IsCoCartesianFibration q)
    (e : (NDelta.over.{u} I) _⦋1⦌) (y : (coCartesianSectionsOver q b : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge (deltaPower.proj q 1 (1 : ℕ))
      ((sectionFamily (q := q) w).app _ (e, (coCartesianSectionsOver q b : SSet.{u}).σ 0 y)) := by
  refine (isCoCartesianEdge_powerValue_iff hq _).1 ((congrArg (fun φ => IsCoCartesianEdge q
    (φ.app (op ⦋1⦌) (e, (coCartesianSectionsOver q b : SSet.{u}).σ 0 y)))
    (sectionFamily_comp_value w)).mpr ?_)
  exact isCoCartesianEdge_uncurry_coCartesianSections
    (𝟙 (coCartesianSectionsOver q b : SSet.{u})) _ y

/-- Every algebra of the family sends all edges to coCartesian ones. -/
theorem isCoCartesianEdge_lift_sectionFamily (hq : IsCoCartesianFibration q)
    (y : (coCartesianSectionsOver q b : SSet.{u}) _⦋0⦌) (e : (NDelta.over.{u} I) _⦋1⦌) :
    IsCoCartesianEdge (deltaPower.proj q 1 (1 : ℕ))
      ((lift (𝟙 _) (SSet.const y) ≫ sectionFamily (q := q) w).app _ e) := by
  rw [NatTrans.comp_app_apply, lift_id_const_app_one]
  exact isCoCartesianEdge_sectionFamily w hq e y

/-- The values at the identity of `⟨1⟩` are those of the section. -/
theorem value_lift_sectionFamily (y : (coCartesianSectionsOver q b : SSet.{u}) _⦋0⦌)
    (t : (NDelta.over.{u} I) _⦋0⦌) :
    (powerValue q 1).app (op ⦋0⦌)
        ((lift (𝟙 _) (SSet.const y) ≫ sectionFamily (q := q) w).app (op ⦋0⦌) t) =
      (sectionValues q b).app (op ⦋0⦌) (g.app (op ⦋0⦌) (gammaVertex (𝟙 _), t), y) := by
  have h₁ : (lift (𝟙 _) (SSet.const y)).app (op ⦋0⦌) t = (t, y) :=
    Prod.ext rfl (SSet.DisjointCopies.const_app_zero y t)
  have h₂ : (lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 (NDelta.over.{u} I ⊗
      (coCartesianSectionsOver q b : SSet.{u})))).app (op ⦋0⦌) (t, y) =
        (gammaVertex (𝟙 (FinPtd.ofGamma.{u}.obj ((1 : ℕ) : SegalGamma))), (t, y)) :=
    Prod.ext (SSet.DisjointCopies.const_app_zero (X := NDelta.over.{u} I ⊗
      (coCartesianSectionsOver q b : SSet.{u})) (gammaVertex (𝟙 _)) (t, y)) rfl
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (sectionFamily_comp_value (q := q) w)
    (op ⦋0⦌)) ((t, y) : (NDelta.over.{u} I ⊗ (coCartesianSectionsOver q b : SSet.{u})) _⦋0⦌)
  refine (congrArg (fun z => (powerValue q 1).app (op ⦋0⦌)
      ((sectionFamily (q := q) w).app (op ⦋0⦌) z)) h₁).trans (h.trans ?_)
  exact congrArg (fun z => ((α_ _ _ _).inv ≫ g ▷ _ ≫ sectionValues q b).app (op ⦋0⦌) z) h₂

/-- The algebras of a family are composite. -/
theorem range_curry_sectionFamily_le (hq : InfinityCat.IsSymmetricMonoidal q)
    (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1), IsDeltaOfSymmetric q r →
      HasGoodRelativeTensorProducts r) :
    SSet.Subcomplex.range (MonoidalClosed.curry (sectionFamily (q := q) w)) ≤
      predAlg (deltaPower.proj q 1 (1 : ℕ))
        (DeltaAlg.IsComposite (deltaPower.proj q 1 (1 : ℕ))) I := by
  obtain ⟨hp, hg'⟩ := ComparisonTheorems.TCPresentation.hasGoodRelativeTensorProducts_deltaPower_one hq hg
  refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun y => ?_)
  · rw [← MonoidalClosed.curry_natural_right, sectionFamily_proj, const_homVertexEquiv]
  · rw [Set.mem_ofPred_eq, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      MonoidalClosed.uncurry_curry]
    refine DeltaAlg.isComposite_of_isCoCartesianEdge hp hg' ?_ fun e => ?_
    · rw [Category.assoc, sectionFamily_proj, lift_fst_assoc, Category.id_comp]
    · exact isCoCartesianEdge_lift_sectionFamily w hq.isCoCartesianFibration y e

end

section Sections

/-- The maps of nerves are natural in the shape. -/
theorem whiskerLeft_comp_wordMap {k l : SimplexCategory} (f : k ⟶ l) :
    _ ◁ (NDelta.overFunctor.{u} 1).map (fun _ => f) ≫ wordMap.{u} l =
      wordMap k ≫ gammaUnder.{u}.map (SegalGamma.ofSimplex.map f.op).op :=
  congrArg (fun Φ => nerveProd _ _ ≫ nerveMap Φ) (wordMaps_naturality.{u} f)

variable (hq : InfinityCat.IsSymmetricMonoidal q) (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
  IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)

/-- Sections as algebras. -/
def toAlgebras (k : SimplexCategory) :
    (gammaSections q).obj (SegalGamma.ofSimplex.obj (op k)) ⟶
      (predAlg (deltaPower.proj q 1 (1 : ℕ)) (DeltaAlg.IsComposite (deltaPower.proj q 1 (1 : ℕ)))
        (fun _ => k) : SSet.{u}) :=
  SSet.Subcomplex.lift (MonoidalClosed.curry (sectionFamily (q := q)
    (wordMap_comp_gammaUnderForget k))) (range_curry_sectionFamily_le _ hq hg)

/-- The diagram of the algebra of a section. -/
theorem toAlgebras_diagram (k : SimplexCategory)
    (σ : ((gammaSections q).obj (SegalGamma.ofSimplex.obj (op k))) _⦋0⦌) :
    (homVertexEquiv _ _).symm ((toAlgebras hq hg k).app _ σ).1 =
      lift (𝟙 _) (SSet.const σ) ≫ sectionFamily (wordMap_comp_gammaUnderForget k) :=
  (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).trans
    (congrArg (lift (𝟙 _) (SSet.const σ) ≫ ·) (MonoidalClosed.uncurry_curry _))

/-- The algebra of a section sends all edges to coCartesian ones. -/
theorem isCoCartesianEdge_toAlgebras (k : SimplexCategory)
    (σ : ((gammaSections q).obj (SegalGamma.ofSimplex.obj (op k))) _⦋0⦌)
    (e : (NDelta.over.{u} fun _ : Fin 1 => k) _⦋1⦌) :
    IsCoCartesianEdge (deltaPower.proj q 1 (1 : ℕ))
      (((homVertexEquiv _ _).symm ((toAlgebras hq hg k).app _ σ).1).app _ e) := by
  refine (congrArg (fun f => IsCoCartesianEdge (deltaPower.proj q 1 (1 : ℕ)) (f.app (op ⦋1⦌) e))
    (toAlgebras_diagram hq hg k σ)).mpr ?_
  exact isCoCartesianEdge_lift_sectionFamily _ hq.isCoCartesianFibration σ e

/-- The values of the algebra of a section are values of the section. -/
theorem value_toAlgebras (k : SimplexCategory)
    (σ : ((gammaSections q).obj (SegalGamma.ofSimplex.obj (op k))) _⦋0⦌)
    (t : (NDelta.over.{u} fun _ : Fin 1 => k) _⦋0⦌) :
    (powerValue q 1).app (op ⦋0⦌)
        (((homVertexEquiv _ _).symm ((toAlgebras hq hg k).app _ σ).1).app (op ⦋0⦌) t) =
      (sectionValues q (gammaUnderForget (SegalGamma.ofSimplex.obj (op k)))).app (op ⦋0⦌)
        ((wordMap k).app (op ⦋0⦌) (gammaVertex (𝟙 _), t), σ) := by
  rw [toAlgebras_diagram]
  exact value_lift_sectionFamily (wordMap_comp_gammaUnderForget k) σ t

/-- **The algebras of sections are natural** in the shape. -/
theorem toAlgebras_naturality (h : PredStable (deltaPower.proj q 1 (1 : ℕ))
    (DeltaAlg.IsComposite (deltaPower.proj q 1 (1 : ℕ)))) {k l : SimplexCategory} (f : k ⟶ l) :
    (gammaSections q).map (SegalGamma.ofSimplex.map f.op) ≫ toAlgebras hq hg k =
      toAlgebras hq hg l ≫ restrAlg h (fun _ => f) := by
  have hι (k) : toAlgebras hq hg k ≫ (predAlg _ _ _).ι = MonoidalClosed.curry
      (sectionFamily (q := q) (wordMap_comp_gammaUnderForget k)) := SSet.Subcomplex.lift_ι _ _
  have hr : restrAlg h (fun _ => f) ≫ (predAlg _ _ _).ι = (predAlg _ _ _).ι ≫
      (MonoidalClosed.pre ((NDelta.overFunctor.{u} 1).map fun _ => f)).app _ :=
    SSet.Subcomplex.lift_ι _ _
  have key := restrictSections_naturality (q := q) (wordMap_comp_gammaUnderForget.{u} l)
    (wordMap_comp_gammaUnderForget.{u} k) (r := (NDelta.overFunctor.{u} 1).map fun _ => f) rfl
      (whiskerLeft_comp_wordMap f) (R := (gammaSections q).map (SegalGamma.ofSimplex.map f.op))
        ((MonoidalClosed.uncurry_natural_left _ _).symm.trans ((congrArg MonoidalClosed.uncurry
          (Category.assoc _ _ _).symm).trans (FurtherTheory.uncurry_gammaSectionsMap _)))
  refine (cancel_mono (predAlg _ _ _).ι).1 ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (hι k)).trans ((MonoidalClosed.curry_natural_left _ _).symm.trans
      ((congrArg MonoidalClosed.curry key).trans
        ((MonoidalClosed.curry_pre_app _ _).symm.trans ?_)))))
  exact (congrArg (· ≫ _) (hι l).symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hr.symm).trans (Category.assoc _ _ _).symm))

end Sections

end Supplements
