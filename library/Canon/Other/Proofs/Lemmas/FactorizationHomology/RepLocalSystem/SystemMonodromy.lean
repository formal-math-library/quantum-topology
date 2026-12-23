import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.NormalForm

/-!
# The monodromy of the system of a monodromy datum

The system of discs of a monodromy datum has that datum as its monodromy: along chosen paths the
datum itself extends the local system of its system to all finite families of points, and the
extension is unique.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace Canon

universe v w u

open AlgebraicRep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {n : ℕ} {M : Type u}
  [TopologicalSpace M]

namespace DiscOpens

variable {U : DiscOpens n M} {c : U.components} {x y z : M}

/-- Path classes inside a component compose. -/
theorem pathIn_trans (hx : x ∈ U.component c) (hy : y ∈ U.component c) (hz : z ∈ U.component c) :
    CategoryStruct.comp (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk y)
      (Z := FundamentalGroupoid.mk z) (pathIn hx hy) (pathIn hy hz) = pathIn hx hz := by
  obtain ⟨p, hp⟩ := exists_path_mem_component hx hy
  obtain ⟨q, hq⟩ := exists_path_mem_component hy hz
  rw [← mk_eq_pathIn p hp hx hy, ← mk_eq_pathIn q hq hy hz,
    ← mk_eq_pathIn (p.trans q) (fun t => ?_) hx hz]
  · exact (Path.Homotopic.Quotient.mk_trans p q).symm
  · simp only [Path.trans_apply]
    split
    exacts [hp _, hq _]

/-- The path class inside a component at one point is trivial. -/
theorem pathIn_self (hx : x ∈ U.component c) :
    pathIn hx hx = 𝟙 (FundamentalGroupoid.mk x) :=
  (mk_eq_pathIn (Path.refl x) (fun _ => hx) hx hx).symm

/-- The path class inside a component is the one inside any component containing it. -/
theorem pathIn_eq_of_le {V : DiscOpens n M} {d : V.components}
    (h : U.component c ≤ V.component d) (hx : x ∈ U.component c) (hy : y ∈ U.component c) :
    pathIn hx hy = pathIn (h hx) (h hy) := by
  obtain ⟨p, hp⟩ := exists_path_mem_component hx hy
  exact (mk_eq_pathIn p hp hx hy).symm.trans
    (mk_eq_pathIn p (fun t => h (hp t)) (h hx) (h hy))

end DiscOpens

variable {E : Type w} [Category.{v} E] {F : AlgebraicRep G ⥤ E} {x₀ : M}
  (θ : RepMonodromy (FundamentalGroup M x₀) F)
  (sp : ∀ y, FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk y) {I J : Type u}

namespace RepMonodromy

/-- The system of discs of a monodromy datum along chosen paths to the points. -/
abbrev systemAlong : DiscSystem G n M E :=
  system (DiscPaths.ofSpokes sp) θ

/-- A path class as a loop at the base point, along the chosen paths. -/
def conjPath {a b : M} (γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) :
    FundamentalGroup M x₀ :=
  sp a ≫ γ ≫ Groupoid.inv (sp b)

/-- The loop of a coordinate of a point in a box: out to the chosen point of its disc, inside the
disc to the coordinate, and back. -/
def boxLoop [Finite I] (b : DiscBox n M I) (x : I → M) (hx : x ∈ b.box) (i : I) :
    FundamentalGroup M x₀ :=
  conjPath sp (DiscOpens.pathIn
    (DiscOpens.mem_component_iff.2
      ⟨(DiscPaths.point (b.index i)).2, DiscPaths.mk_point (b.index i)⟩)
    (DiscBox.mem_box.1 hx i))

/-- The projection of a path class of families to a coordinate. -/
def coordinate {a b : FundamentalGroupoid (I → M)} (γ : a ⟶ b) (i : I) :
    FundamentalGroupoid.mk (a.as i) ⟶ FundamentalGroupoid.mk (b.as i) :=
  (FundamentalGroupoid.map ⟨fun y : I → M => y i, continuous_apply i⟩).map γ

/-- The chosen class inside a disc is the class inside its component. -/
theorem inner_eq_pathIn {U : DiscOpens n M} {a b : (U.toOpens : Set M)} {c : U.components}
    (hac : ConnectedComponents.mk a = c) (hab : ConnectedComponents.mk a = ConnectedComponents.mk b)
    (hb : b.1 ∈ U.component c) :
    (DiscPaths.ofSpokes sp).inner U a b hab =
      DiscOpens.pathIn (DiscOpens.mem_component_iff.2 ⟨a.2, hac⟩) hb := by
  subst hac
  rfl

variable [Finite I] [Finite J]

/-- The inverse of the action of a family pulled back along a map of index types. -/
theorem hom_comp_inv (f : I → J) (δ : J → FundamentalGroup M x₀)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    (θ.hom J δ).inv.app ((restrict (groupFunctorPiMap G f)).obj W) =
      (θ.hom I ((δ ∘ f)⁻¹)).hom.app W := by
  have e := θ.hom_comp f δ⁻¹ W
  rw [map_inv] at e
  exact e.symm

/-- The datum as a functor on families of points, extending the local system of its system. -/
def extension : LocalSystemExtension (DiscBox.box (n := n) (M := M) (I := I))
    ((θ.systemAlong sp).boxFunctor I) where
  functor :=
    { obj _ := restrict (powerDiag G I) ⋙ F
      map γ := (θ.hom I fun i => conjPath sp (coordinate γ i)).hom
      map_id a := by
        have e : (fun i => conjPath sp (coordinate (𝟙 a) i)) = 1 := funext fun i => by
          simp only [conjPath, coordinate, CategoryTheory.Functor.map_id]
          exact (congrArg (sp _ ≫ ·) (Category.id_comp _)).trans (Groupoid.comp_inv _)
        rw [e, map_one]
        rfl
      map_comp γ δ := by
        have e : (fun i => conjPath sp (coordinate (γ ≫ δ) i)) =
            (fun i => conjPath sp (coordinate δ i)) * fun i => conjPath sp (coordinate γ i) :=
          funext fun i => by
            rw [Pi.mul_apply, End.mul_def]
            simp only [conjPath, coordinate, Functor.map_comp, Category.assoc, Groupoid.inv_eq_inv]
            refine congrArg (sp _ ≫ ·) ?_
            exact (Category.assoc _ _ _).trans (((Category.assoc _ _ _).trans
              (congrArg ((FundamentalGroupoid.map _).map γ ≫ ·)
                (IsIso.inv_hom_id_assoc (sp _) _))).symm)
        rw [e, map_mul]
        rfl }
  germ b x hx := θ.hom I (boxLoop sp b x hx)
  map_germ {a b} h x ha hb := by
    ext W
    obtain ⟨U, p⟩ := a
    obtain ⟨V, q⟩ := b
    obtain ⟨hUV', e⟩ := h
    have hUV : U ≤ V := hUV'
    change DiscOpens.componentsMap hUV ∘ p = q at e
    subst e
    have key : boxLoop sp (⟨U, p⟩ : DiscBox n M I) x ha =
        boxLoop sp ⟨V, DiscOpens.componentsMap hUV ∘ p⟩ x hb *
          ((DiscPaths.ofSpokes sp).loop hUV ∘ p)⁻¹ := funext fun i => by
      rw [Pi.mul_apply, Pi.inv_apply, eq_mul_inv_iff_mul_eq, End.mul_def]
      simp only [boxLoop, conjPath, DiscPaths.loop, Function.comp_apply, Category.assoc,
        Groupoid.inv_eq_inv]
      refine congrArg (sp _ ≫ ·) ?_
      refine (congrArg (_ ≫ ·) (IsIso.inv_hom_id_assoc _ _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      refine (congrArg (_ ≫ ·) (DiscOpens.pathIn_eq_of_le
        (DiscOpens.component_le_componentsMap hUV) _ _)).trans ?_
      have hd := DiscPaths.mk_point (DiscOpens.componentsMap hUV (p i))
      exact (congrArg (· ≫ _) (inner_eq_pathIn sp hd _ _)).trans (DiscOpens.pathIn_trans _ _ _)
    refine Eq.trans ?_ (NatTrans.congr_app (congrArg (fun z : Aut _ => z.hom)
      ((congrArg (θ.hom I) key).trans ((θ.hom I).map_mul _ _))) W).symm
    have h' : (⟨U, p⟩ : DiscBox n M I) ≤ ⟨V, DiscOpens.componentsMap hUV ∘ p⟩ := ⟨hUV, rfl⟩
    show ((θ.systemAlong sp).boxMap h').app W ≫ _ = _ ≫ _
    refine congrArg (· ≫ _) ?_
    refine ((θ.systemAlong sp).boxMap_app _ W).trans ?_
    refine (Category.comp_id _).trans ?_
    exact hom_comp_inv θ p ((DiscPaths.ofSpokes sp).loop hUV) W
  germ_map b x y γ hx hy hγ := by
    rw [show boxLoop sp b y hy =
        (fun i => conjPath sp (coordinate (a := ⟨x⟩) (b := ⟨y⟩) (Path.Homotopic.Quotient.mk γ) i)) *
          boxLoop sp b x hx from funext fun i => ?_, map_mul]
    · rfl
    · rw [Pi.mul_apply, End.mul_def]
      simp only [boxLoop, conjPath, coordinate, Category.assoc, Groupoid.inv_eq_inv,
        IsIso.inv_hom_id_assoc]
      refine congrArg (sp _ ≫ ·) ?_
      refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
      refine ((congrArg (_ ≫ ·) ?_).trans
        (DiscOpens.pathIn_trans _ (DiscBox.mem_box.1 hx i) _)).symm
      exact DiscOpens.mk_eq_pathIn (γ.map (continuous_apply i))
        (fun t => DiscBox.mem_box.1 (hγ t) i) _ _

section Comparison

/-- A comparison along a chain of three squares. -/
theorem chain_comparison {C : Type*} [Category C] {X A A' B X' Y' : C} {g : X ⟶ A} {a : A ⟶ A'}
    {b : A' ⟶ B} {c : A ⟶ X'} {c' : A' ⟶ Y'} {e : B ⟶ Y'} {χ : X ⟶ X'} {d : X' ⟶ Y'}
    (hg : g ≫ c = χ) (hn : a ≫ c' = c ≫ d) (hb : b ≫ e = c') :
    (g ≫ a ≫ b) ≫ e = χ ≫ d := by
  rw [Category.assoc, Category.assoc, hb, hn, reassoc_of% hg]

variable [IsHausdorffLocallyEuclidean n M]

/-- The transport of the system of a datum is the datum. -/
def comparison (I : Type u) [Finite I] :
    ((θ.systemAlong sp (n := n)).localSystem I).functor ≅ (θ.extension sp (n := n)).functor :=
  LocalSystemExtension.mapIso DiscBox.isDownDirectedCover' (Iso.refl _) _ _

/-- On germs the comparison is the action of the loops of the coordinates. -/
theorem germ_comparison (b : DiscBox n M I) (x : I → M) (hx : x ∈ b.box)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    (((θ.systemAlong sp).localSystem I).germ b x hx).hom.app W ≫
        ((θ.comparison sp I (n := n)).hom.app ⟨x⟩).app W =
      (θ.hom I (boxLoop sp b x hx)).hom.app W :=
  (NatTrans.congr_app (LocalSystemExtension.germ_mapHom DiscBox.isDownDirectedCover'
    (Iso.refl _).hom _ (θ.extension sp) b x hx) W).trans (Category.id_comp _)

/-- The comparison commutes with pulling back families of points. -/
theorem pullAt_comparison (f : I → J) (x : J → M) (W : AlgebraicRep (groupFunctorPi k G I)) :
    ((θ.systemAlong sp (n := n)).pullAt f x).hom.app W ≫
        ((θ.comparison sp J (n := n)).hom.app ⟨x⟩).app
          ((restrict (groupFunctorPiMap G f)).obj W) =
      ((θ.comparison sp I (n := n)).hom.app ⟨x ∘ f⟩).app W := by
  obtain ⟨b, hb⟩ := (DiscBox.isDownDirectedCover' (n := n) (M := M) (I := J)).covers x
  refine (cancel_epi ((((θ.systemAlong sp).localSystem I).germ (DiscBox.reindex f b) (x ∘ f)
    (DiscBox.mem_box_reindex f hb)).hom.app W)).1 ?_
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((θ.systemAlong sp).germ_pullAt f b x hb W))).trans ?_
  refine (θ.germ_comparison sp b x hb _).trans ?_
  exact ((θ.germ_comparison sp (DiscBox.reindex f b) (x ∘ f) _ W).trans
    (θ.hom_comp f (boxLoop sp b x hb) W)).symm

/-- The value of the system of a datum at the base point is its functor. -/
def baseFunctorIso : (θ.systemAlong sp (n := n)).baseFunctor x₀ ≅ F :=
  Functor.isoWhiskerLeft (restrict (powerEval G PUnit PUnit.unit))
    ((θ.comparison sp PUnit.{u + 1} (n := n)).app ⟨fun _ => x₀⟩)

/-- At a constant family the comparison is the one at the base point. -/
theorem baseIso_comparison (W : AlgebraicRep (groupFunctorPi k G I)) :
    ((θ.systemAlong sp (n := n)).baseIso x₀ I).hom.app W ≫
        (θ.baseFunctorIso sp (n := n)).hom.app ((restrict (powerDiag G I)).obj W) =
      ((θ.comparison sp I (n := n)).hom.app ⟨fun _ => x₀⟩).app W :=
  θ.pullAt_comparison sp (fun _ : I => PUnit.unit) (fun _ => x₀) W

/-- If the path chosen to the base point is constant, the monodromy of the system of a datum is the
datum. -/
theorem intertwines_baseFunctorIso (hsp : sp x₀ = 𝟙 _) :
    ((θ.systemAlong sp (n := n)).monodromy x₀).Intertwines θ
      (θ.baseFunctorIso sp (n := n)).hom := by
  intro I _ γ W
  have e : (fun i => conjPath sp
      (coordinate (a := ⟨fun _ : I => x₀⟩) (b := ⟨fun _ : I => x₀⟩) (familyPath γ) i)) = γ :=
    funext fun i => by
      simp only [conjPath, hsp, Groupoid.inv_eq_inv, IsIso.inv_id, Category.comp_id,
        Category.id_comp]
      exact Path.Homotopic.proj_pi i γ
  have he := NatTrans.congr_app ((θ.comparison sp I (n := n)).hom.naturality
    (X := ⟨fun _ : I => x₀⟩) (Y := ⟨fun _ : I => x₀⟩) (familyPath γ)) W
  rw [DiscSystem.monodromy_hom_app]
  refine (DiscSystem.conj_comm (((θ.systemAlong sp).baseIso x₀ I).app W) (Iso.refl _)
    ((θ.baseIso_comparison sp W).trans (Category.comp_id _).symm) he).trans ?_
  refine congrArg (_ ≫ ·) ((Category.id_comp _).trans ((Category.comp_id _).trans ?_))
  exact congrArg (fun z => ((θ.hom I z).hom).app W) e

/-- The normal form of the system of a datum is the comparison of the functors. -/
theorem normalForm_baseFunctorIso (hsp : sp x₀ = 𝟙 _) (U : DiscOpens n M)
    (W : AlgebraicRep (groupFunctorPi k G U.components)) :
    ((θ.systemAlong sp).normalForm sp U).hom.app W ≫
      (θ.baseFunctorIso sp (n := n)).hom.app ((restrict (powerDiag G U.components)).obj W) =
        𝟙 _ := by
  have hg := θ.germ_comparison sp (⟨U, id⟩ : DiscBox n M U.components) _
    (DiscSystem.mem_box_point U) W
  have hn := NatTrans.congr_app ((θ.comparison sp U.components (n := n)).hom.naturality
    (X := ⟨fun c => (DiscPaths.point c).1⟩) (Y := ⟨fun _ : U.components => x₀⟩)
    (familyPath fun c => Groupoid.inv (sp (DiscPaths.point c).1))) W
  have hb := θ.baseIso_comparison sp (n := n) W
  rw [DiscSystem.normalForm_app]
  refine (chain_comparison hg hn hb).trans ?_
  have e₁ : boxLoop sp (⟨U, id⟩ : DiscBox n M U.components) _ (DiscSystem.mem_box_point U) = 1 :=
    funext fun c => by
      show conjPath sp (DiscOpens.pathIn _ _) = 1
      rw [DiscOpens.pathIn_self]
      exact (congrArg (sp _ ≫ ·) (Category.id_comp _)).trans (Groupoid.comp_inv _)
  have e₂ : (fun c : U.components => conjPath sp (coordinate
      (a := ⟨fun c => (DiscPaths.point c).1⟩) (b := ⟨fun _ : U.components => x₀⟩)
        (familyPath fun c => Groupoid.inv (sp (DiscPaths.point c).1)) c)) = 1 :=
    funext fun c => by
      simp only [conjPath, hsp, Groupoid.inv_eq_inv, IsIso.inv_id, Category.comp_id]
      exact (congrArg (sp _ ≫ ·) (Path.Homotopic.proj_pi c _)).trans (IsIso.hom_inv_id _)
  refine (congrArg₂ (fun y z => (θ.hom U.components y).hom.app W ≫ (θ.hom U.components z).hom.app W)
    e₁ e₂).trans ?_
  rw [map_one]
  exact Category.comp_id _

end Comparison

end RepMonodromy

end Canon

end
