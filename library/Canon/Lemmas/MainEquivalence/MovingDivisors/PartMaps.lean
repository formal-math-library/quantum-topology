import Canon.Lemmas.CategoryTheory.CompHEq
import Canon.Lemmas.MainEquivalence.Torsors.SubalgebraMaps
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.DescendedPoints
import Canon.MainEquivalence.PartialBundles

/-!
# Maps of bundles on a family come from algebras of finite type

Two maps to a bundle on a quasi-compact and quasi-separated family over `S` from bundles over
algebras of finite type factor through a map from a third bundle over an algebra of finite type.

## Main result

* `MainEquivalence.PartialBundle.exists_finiteType_factor`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor Limits Opposite ReducedPoints

namespace MainEquivalence.PartialBundle

variable {k : Type u} [CommRing k] {S : CommAlgCat.{u} k} {U G : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} [GrpObj G]

/-- The maps of inverse images of a family are cartesian. -/
theorem isPullback_familyPullbackMap {A B : CommAlgCat.{u} k} {f : S ⟶ A} {g : S ⟶ B} (m : A ⟶ B)
    (h : f ≫ m = g) : IsPullback (familyPullbackMap p m h) (pullback.snd _ _) (pullback.snd _ _)
      ((algSpec (.of k)).map m.op) := by
  refine .of_right ?_ (familyPullbackMap_snd p m h) (IsPullback.of_hasPullback _ _)
  rw [familyPullbackMap_fst, ← Functor.map_comp, ← op_comp, h]
  exact .of_hasPullback _ _

/-- Maps of torsors factor through maps over factors of their base maps. -/
private theorem exists_lift_mapOver {Y Y' Y'' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y}
    {g : Y'' ⟶ Y'} {h : Y'' ⟶ Y} {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'}
    {R : SchemeTorsor G Y''} (e : MapOver f Q P) (e' : MapOver h R P) (w : g ≫ f = h) :
    ∃ t : MapOver g R Q, t.hom ≫ e.hom = e'.hom :=
  ⟨_, MapOver.lift_hom_fst e e' g w⟩

/-- Two maps of bundles on a family factor through a third bundle when their parts do. -/
private theorem exists_factor {b b₁ b₂ : PartialBundle p G} {m : b₁ ⟶ b} {n : b₂ ⟶ b}
    {A : CommAlgCat.{u} k} (hA : Algebra.FiniteType k A) {β : S ⟶ A}
    {P : SchemeTorsor G (familyPullback p β)} {f₁ : b₁.algebra ⟶ A} {h₁ : b₁.base ≫ f₁ = β}
    (q₁ : MapOver (familyPullbackMap p f₁ h₁) P b₁.torsor) {f₂ : b₂.algebra ⟶ A}
    {h₂ : b₂.base ≫ f₂ = β} (q₂ : MapOver (familyPullbackMap p f₂ h₂) P b₂.torsor)
    {g : A ⟶ b.algebra} {h : β ≫ g = b.base} (t : MapOver (familyPullbackMap p g h) b.torsor P)
    (hm : f₁ ≫ g = m.map) (hm' : t.hom ≫ q₁.hom = m.torsor.hom) (hn : f₂ ≫ g = n.map)
    (hn' : t.hom ≫ q₂.hom = n.torsor.hom) :
    ∃ (c : PartialBundle p G) (f : b₁ ⟶ c) (g : b₂ ⟶ c) (h : c ⟶ b),
      Algebra.FiniteType k c.algebra ∧ f ≫ h = m ∧ g ≫ h = n :=
  ⟨⟨A, β, P⟩, ⟨f₁, h₁, q₁⟩, ⟨f₂, h₂, q₂⟩, ⟨g, h, t⟩, hA,
    Hom.ext hm (comp_eq_of_heq hm' rfl rfl rfl .rfl .rfl .rfl),
    Hom.ext hn (comp_eq_of_heq hn' rfl rfl rfl .rfl .rfl .rfl)⟩

variable [IsAffineHom G.hom] [CompactSpace U.left] [QuasiSeparatedSpace U.left]

/-- **Two maps of bundles on a family** from algebras of finite type factor through a third one. -/
theorem exists_finiteType_factor {b b₁ b₂ : PartialBundle p G} (m : b₁ ⟶ b) (n : b₂ ⟶ b)
    (h₁ : Algebra.FiniteType k b₁.algebra) (h₂ : Algebra.FiniteType k b₂.algebra) :
    ∃ (c : PartialBundle p G) (f : b₁ ⟶ c) (g : b₂ ⟶ c) (h : c ⟶ b),
      Algebra.FiniteType k c.algebra ∧ f ≫ h = m ∧ g ≫ h = n := by
  obtain ⟨S₀, m₁, n₁, hm, hn⟩ := SatakeTheory.exists_common_subalgebra m.map n.map h₁ h₂
  let ι : (diagram b.algebra).obj S₀ ⟶ b.algebra := CommAlgCat.ofHom S₀.1.val
  have hι : (b₁.base ≫ m₁) ≫ ι = b.base := by rw [Category.assoc, hm, m.base_map]
  have hn₁ : b₂.base ≫ n₁ = b₁.base ≫ m₁ := by
    have h : (b₂.base ≫ n₁) ≫ ι = (b₁.base ≫ m₁) ≫ ι := by rw [hι, Category.assoc, hn, n.base_map]
    exact CommAlgCat.hom_ext (AlgHom.ext fun x => Subtype.ext (congr(($h).hom x)))
  have hY : IsAffineHom (pullback.fst p ((algSpec (.of k)).map (b₁.base ≫ m₁).op)).left :=
    MorphismProperty.of_isPullback ((IsPullback.of_hasPullback p _).map (Over.forget _)).flip
      (inferInstanceAs (IsAffineHom (Spec.map _)))
  have : CompactSpace (familyPullback p (b₁.base ≫ m₁)).left :=
    QuasiCompact.compactSpace_of_compactSpace
      (pullback.fst p ((algSpec (.of k)).map (b₁.base ≫ m₁).op)).left
  have : QuasiSeparatedSpace (familyPullback p (b₁.base ≫ m₁)).left :=
    quasiSeparatedSpace_of_quasiSeparated
      (pullback.fst p ((algSpec (.of k)).map (b₁.base ≫ m₁).op)).left
  let q₁ := MapOver.ofPullback b₁.torsor (familyPullbackMap p m₁ rfl)
  let q₂ := MapOver.ofPullback b₂.torsor (familyPullbackMap p n₁ hn₁)
  obtain ⟨a, ha⟩ := exists_lift_mapOver q₁ m.torsor (familyPullbackMap_comp p rfl hι _ hm)
  obtain ⟨a', ha'⟩ := exists_lift_mapOver q₂ n.torsor (familyPullbackMap_comp p hn₁ hι _ hn)
  obtain ⟨T, hT, H⟩ := exists_subalgebra_mapOver (isPullback_familyPullbackMap ι hι) a a'
  let i := (diagram b.algebra).map (homOfLE hT)
  let j : (diagram b.algebra).obj T ⟶ b.algebra := CommAlgCat.ofHom T.1.val
  have hij : i ≫ j = ι := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  have hi : (b₁.base ≫ m₁ ≫ i) ≫ j = b.base := by
    rw [← hι, Category.assoc, Category.assoc, Category.assoc, hij]
  let q := MapOver.ofPullback (b₁.torsor.pullback (familyPullbackMap p m₁ rfl))
    (familyPullbackMap p i (Category.assoc _ _ _))
  obtain ⟨t, ht⟩ := exists_lift_mapOver q a (familyPullbackMap_comp p _ hi hι hij)
  obtain ⟨d, hd⟩ : ∃ d : MapOver (familyPullbackMap p i (Category.assoc _ _ _)) _
      (b₂.torsor.pullback (familyPullbackMap p n₁ hn₁)), t.hom ≫ d.hom = a'.hom := by
    obtain ⟨d, hd⟩ := H (isPullback_familyPullbackMap i (Category.assoc b₁.base m₁ i)) q
    exact ⟨d, comp_eq_of_category_heq (hd t (comp_eq_of_category_heq ht rfl .rfl .rfl .rfl .rfl .rfl
      .rfl .rfl) (familyPullbackMap_snd _ _ _)) rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl⟩
  exact exists_factor ((Subalgebra.fg_iff_finiteType _).1 T.2)
    (q.compOver q₁ (familyPullbackMap_comp p rfl _ rfl rfl))
    (d.compOver q₂ (familyPullbackMap_comp p _ _ (by rw [reassoc_of% hn₁]) rfl)) t hm
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ht).trans ha)) hn
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hd).trans ha'))

end MainEquivalence.PartialBundle

end
