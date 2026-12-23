import Canon.Lemmas.InfinityCat.CoCartesianSectionsCover
import Canon.Lemmas.InfinityCat.LeftFibrationComponents
import Canon.Lemmas.MainEquivalence.Nilpotency.ComposedHomotopies
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.FirstPower

/-!
# Components of homotopies over the base of a left fibration

The components of the homotopies over the base of a left fibration are closed under composition,
inverses, restriction and images.  For maps out of nerves they are isomorphisms of functors to the
homotopy category.  Such isomorphisms that come from homotopies compose along a natural
transformation and along a map of left fibrations.

## Main definitions

* `SatakeTheory.MainEquivalence.AreComponents`: morphisms that are the components of a homotopy.
* `SatakeTheory.MainEquivalence.IsRealized`: isomorphisms of values that come from a homotopy.

## Main results

* `SatakeTheory.MainEquivalence.exists_areComponents_comp`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo homotopyHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {K D A : SSet.{u}}

/-- The morphisms `a` are the classes of the components of a homotopy over the base. -/
def AreComponents (p : D ⟶ A) {F G : K ⟶ D} (a : ∀ c : K _⦋0⦌,
    (HomotopyCategory.mk (F.app (op ⦋0⦌) c) : ((truncation 2).obj D).HomotopyCategory) ⟶
      HomotopyCategory.mk (G.app (op ⦋0⦌) c)) : Prop :=
  ∃ (H : K ⊗ Δ[1] ⟶ D) (H₀ : ι₀ ≫ H = F) (H₁ : ι₁ ≫ H = G), H ≫ p = fst _ _ ≫ F ≫ p ∧
    ∀ c, HomotopyCategory.homMk (MapEdge.component H H₀ H₁ c).toTruncated = a c

namespace AreComponents

variable {p : D ⟶ A} {F G G' : K ⟶ D}
  {a : ∀ c : K _⦋0⦌,
    (HomotopyCategory.mk (F.app (op ⦋0⦌) c) : ((truncation 2).obj D).HomotopyCategory) ⟶
      HomotopyCategory.mk (G.app (op ⦋0⦌) c)}
  {a' : ∀ c : K _⦋0⦌,
    (HomotopyCategory.mk (G.app (op ⦋0⦌) c) : ((truncation 2).obj D).HomotopyCategory) ⟶
      HomotopyCategory.mk (G'.app (op ⦋0⦌) c)}

/-- They are natural along maps of simplicial sets into the source. -/
theorem whisker (h : AreComponents p a) {K' : SSet.{u}} (m : K' ⟶ K) :
    AreComponents (F := m ≫ F) (G := m ≫ G) p fun c => a (m.app (op ⦋0⦌) c) := by
  obtain ⟨H, H₀, H₁, hH, ha⟩ := h
  refine ⟨m ▷ Δ[1] ≫ H, (ι₀_comp_assoc _ _).trans (congrArg (m ≫ ·) H₀),
    (ι₁_comp_assoc _ _).trans (congrArg (m ≫ ·) H₁), ?_, fun c => ?_⟩
  · rw [Category.assoc, hH, whiskerRight_fst_assoc, Category.assoc]
  · refine Eq.trans (congrArg (fun e : Edge _ _ => HomotopyCategory.homMk e.toTruncated)
      (Edge.ext ?_)) (ha (m.app (op ⦋0⦌) c))
    exact congrArg SSet.yonedaEquiv (by
      rw [lift_whiskerRight_assoc, const_comp])

/-- Their images under a map over the base. -/
theorem map (h : AreComponents p a) {D' : SSet.{u}} {p' : D' ⟶ A} (f : D ⟶ D') (hf : f ≫ p' = p) :
    AreComponents (F := F ≫ f) (G := G ≫ f) p' fun c => (mapHo f).map (a c) := by
  obtain ⟨H, H₀, H₁, hH, ha⟩ := h
  refine ⟨H ≫ f, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) H₀),
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) H₁), ?_, fun c => ?_⟩
  · rw [Category.assoc, Category.assoc, hf, hH]
  · refine Eq.trans (congrArg (fun e : Edge _ _ => HomotopyCategory.homMk e.toTruncated)
      (Edge.ext ?_)) ((Truncated.mapHomotopyCategory_homMk _ _).symm.trans
        (congrArg (mapHo f).map (ha c)))
    exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _)

variable [Quasicategory D] (hp : leftFibrations p)

include hp

/-- They have inverses. -/
theorem exists_inv (h : AreComponents p a) : ∃ b : ∀ c : K _⦋0⦌,
    (HomotopyCategory.mk (G.app (op ⦋0⦌) c) : ((truncation 2).obj D).HomotopyCategory) ⟶
      HomotopyCategory.mk (F.app (op ⦋0⦌) c),
    AreComponents p b ∧ (∀ c, a c ≫ b c = 𝟙 _) ∧ ∀ c, b c ≫ a c = 𝟙 _ := by
  suffices key : ∀ {F G : K ⟶ D} {a : ∀ c : K _⦋0⦌,
      (HomotopyCategory.mk (F.app (op ⦋0⦌) c) : ((truncation 2).obj D).HomotopyCategory) ⟶
        HomotopyCategory.mk (G.app (op ⦋0⦌) c)}, AreComponents p a → ∃ b : ∀ c : K _⦋0⦌,
      (HomotopyCategory.mk (G.app (op ⦋0⦌) c) : ((truncation 2).obj D).HomotopyCategory) ⟶
        HomotopyCategory.mk (F.app (op ⦋0⦌) c), AreComponents p b ∧ ∀ c, a c ≫ b c = 𝟙 _ by
    obtain ⟨b, hb, hab⟩ := key h
    obtain ⟨a', -, hba⟩ := key hb
    refine ⟨b, hb, hab, fun c => ?_⟩
    have e : a c = a' c := (Category.comp_id _).symm.trans ((congrArg (a c ≫ ·) (hba c)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a' c) (hab c)).trans
        (Category.id_comp _))))
    exact (congrArg (b c ≫ ·) e).trans (hba c)
  intro F G a h
  obtain ⟨H, H₀, H₁, hH, ha⟩ := h
  obtain ⟨L, L₀, L₁, hL, h⟩ := exists_homotopy_of_homotopies hp H₀ H₁ hH
    (H' := fst _ _ ≫ F) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (Category.assoc _ _ _)
  refine ⟨_, ⟨L, L₀, L₁, hL, fun c => rfl⟩, fun c => ?_⟩
  refine (congrArg (· ≫ _) (ha c)).symm.trans ((h c).trans ?_)
  refine (congrArg (fun e : Edge _ _ => HomotopyCategory.homMk e.toTruncated)
    (MapEdge.component_fst F c _ _)).trans ?_
  exact HomotopyCategory.homMk_id _

/-- They compose. -/
theorem comp (h : AreComponents p a) (h' : AreComponents p a') :
    AreComponents p fun c => a c ≫ a' c := by
  obtain ⟨b, ⟨H, H₀, H₁, hH, hb⟩, hab, -⟩ := h.exists_inv hp
  obtain ⟨H', H₀', H₁', hH', ha'⟩ := h'
  obtain ⟨L, L₀, L₁, hL, hLc⟩ := exists_homotopy_of_homotopies hp H₀ H₁ hH H₀' H₁' hH'
  refine ⟨L, L₀, L₁, hL, fun c => ?_⟩
  have e := (congrArg (· ≫ _) (hb c)).symm.trans ((hLc c).trans (ha' c))
  refine Eq.trans ?_ (congrArg (a c ≫ ·) e)
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hab c)).trans
    (Category.id_comp _))).symm

end AreComponents

section Functors

variable {J L L' : Type (u + 1)} [Category.{u} J] [Category.{u} L] [Category.{u} L']
  {D D' A : SSet.{u + 1}}

/-- The values of a composite with the nerve of a functor. -/
theorem mk_nerveMap_app (T : J ⥤ L) (s : nerve L ⟶ D) (q : J) :
    (HomotopyCategory.mk ((nerveMap T ≫ s).app (op ⦋0⦌) (nerveEquiv.symm q)) :
      ((truncation 2).obj D).HomotopyCategory) = (T ⋙ nerveToHo ⋙ mapHo s).obj q :=
  congrArg (fun x => (HomotopyCategory.mk (s.app (op ⦋0⦌) x) :
      ((truncation 2).obj D).HomotopyCategory))
    (show (nerveMap T).app (op ⦋0⦌) (nerveEquiv.symm q) = nerveEquiv.symm (T.obj q) from
      ComposableArrows.ext₀ rfl)

/-- An isomorphism of the values of two maps from a nerve comes from a homotopy over the base. -/
def IsRealized (p : D ⟶ A) {F : nerve J ⟶ D} {T : J ⥤ L} {s : nerve L ⟶ D}
    (θ : nerveToHo ⋙ mapHo F ≅ T ⋙ nerveToHo ⋙ mapHo s) : Prop :=
  ∃ a, AreComponents (F := F) (G := nerveMap T ≫ s) p a ∧
    ∀ q, a (nerveEquiv.symm q) ≫ eqToHom (mk_nerveMap_app T s q) = θ.hom.app q

variable [Quasicategory D] {p : D ⟶ A}

/-- Maps that are equivalent over the base have such an isomorphism. -/
theorem exists_isRealized [Quasicategory A] (hp : leftFibrations p) {F : nerve J ⟶ D}
    {T : J ⥤ L} {s : nerve L ⟶ D} (h : AreNaturallyEquivalentOver p F (nerveMap T ≫ s)) :
    ∃ θ : nerveToHo ⋙ mapHo F ≅ T ⋙ nerveToHo ⋙ mapHo s, IsRealized p θ := by
  obtain ⟨-, H, H₀, H₁, hH, -⟩ := h
  have := isIso_homotopyHo hp H₀ H₁ hH
  obtain ⟨e, he⟩ : ∃ e : nerveToHo ⋙ mapHo (nerveMap T ≫ s) ≅ T ⋙ nerveToHo ⋙ mapHo s,
      ∀ q, e.hom.app q = eqToHom (mk_nerveMap_app T s q) := by
    have h := comp_nerveToHo_map T s
    refine ⟨eqToIso h.symm, fun q => ?_⟩
    exact (congrArg (fun f : (nerveToHo ⋙ mapHo (nerveMap T ≫ s)) ⟶ T ⋙ nerveToHo ⋙ mapHo s =>
      f.app q) (eqToIso.hom h.symm)).trans (eqToHom_app h.symm q)
  exact ⟨Functor.isoWhiskerLeft nerveToHo (asIso (homotopyHo H H₀ H₁)) ≪≫ e,
    ⟨_, ⟨H, H₀, H₁, hH, fun _ => rfl⟩, fun q => (congrArg (_ ≫ ·) (he q)).symm⟩⟩

/-- A composite of morphisms, two of which cancel. -/
theorem comp_comp_eq {C : Type*} [Category* C] {x₀ x₁ x₂ x₃ x₄ y₁ y₂ y₃ : C} {a : x₀ ⟶ x₁}
    {c : x₁ ⟶ x₂} {b₁ : x₂ ⟶ x₃} {a₁ : x₃ ⟶ x₄} {u : x₄ ⟶ y₃} {v : y₃ ⟶ y₂} {i : x₃ ⟶ y₃}
    {b : x₃ ⟶ x₂} {j : x₂ ⟶ y₂} {k : x₁ ⟶ y₁} {w : y₁ ⟶ y₂} {t : x₀ ⟶ y₁} (h₁ : a₁ ≫ u = i)
    (h₂ : i ≫ v = b ≫ j) (h₃ : b₁ ≫ b = 𝟙 _) (h₄ : c ≫ j = k ≫ w) (h₅ : a ≫ k = t) :
    (((a ≫ c) ≫ b₁) ≫ a₁) ≫ u ≫ v = t ≫ w := by
  rw [Category.assoc, reassoc_of% h₁, h₂, Category.assoc, reassoc_of% h₃, Category.assoc, h₄,
    reassoc_of% h₅]

omit [Quasicategory D] in
/-- Morphisms at equal vertices. -/
theorem eqToHom_comp_of_eq {K : SSet.{u + 1}} {F G : K ⟶ D} (b : ∀ c : K _⦋0⦌,
    (HomotopyCategory.mk (F.app (op ⦋0⦌) c) : ((truncation 2).obj D).HomotopyCategory) ⟶
      HomotopyCategory.mk (G.app (op ⦋0⦌) c)) {c c' : K _⦋0⦌} (e : c = c')
    (h : (HomotopyCategory.mk (F.app (op ⦋0⦌) c) : ((truncation 2).obj D).HomotopyCategory) =
      HomotopyCategory.mk (F.app (op ⦋0⦌) c')) :
    eqToHom h ≫ b c' = b c ≫ eqToHom (congrArg (fun c => (HomotopyCategory.mk (G.app (op ⦋0⦌) c) :
      ((truncation 2).obj D).HomotopyCategory)) e) := by
  subst e
  exact (Category.id_comp _).trans (Category.comp_id _).symm

omit [Quasicategory D] in
/-- The components of the homotopy of a natural transformation. -/
theorem homMk_nerveHomotopy {T T' : J ⥤ L} (α : T ⟶ T') (s : nerve L ⟶ D)
    (h₀ : ι₀ ≫ nerveHomotopy α ≫ s = nerveMap T ≫ s)
    (h₁ : ι₁ ≫ nerveHomotopy α ≫ s = nerveMap T' ≫ s) (q : J) :
    HomotopyCategory.homMk (MapEdge.component (nerveHomotopy α ≫ s) h₀ h₁
        (nerveEquiv.symm q)).toTruncated ≫ eqToHom (mk_nerveMap_app T' s q) =
      eqToHom (mk_nerveMap_app T s q) ≫ (mapHo s).map (nerveToHo.map (α.app q)) := by
  have e (T : J ⥤ L) : (nerveMap T ≫ s).app (op ⦋0⦌) (nerveEquiv.symm q) =
      s.app (op ⦋0⦌) (nerveEquiv.symm (T.obj q)) :=
    congrArg (s.app (op ⦋0⦌)) (show (nerveMap T).app (op ⦋0⦌) (nerveEquiv.symm q) =
      nerveEquiv.symm (T.obj q) from ComposableArrows.ext₀ rfl)
  refine (homMk_ofEq (MapEdge.component (nerveHomotopy α ≫ s) h₀ h₁ (nerveEquiv.symm q)) (e T)
    (e T') (mk_nerveMap_app T s q) (mk_nerveMap_app T' s q)).trans ?_
  refine congrArg (eqToHom (mk_nerveMap_app T s q) ≫ ·) (Eq.trans ?_
    (Truncated.mapHomotopyCategory_homMk _ _).symm)
  refine congrArg (fun e : Edge _ _ => HomotopyCategory.homMk e.toTruncated) (Edge.ext ?_)
  exact ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
    (SSet.yonedaEquiv_comp _ _)).trans (congrArg (s.app (op ⦋1⦌)) (component_nerveHomotopy α q))

/-- **Composites**: isomorphisms over the base of the values of `F` with those of `s ∘ T`, of the
values of `F'` with those of `s' ∘ T'` and of the map `f` of the bases of `s'` with `s ∘ I` give one
of `F` with `f ∘ F'`. -/
theorem exists_areComponents_comp (hp : leftFibrations p) {p' : D' ⟶ A} {f : D' ⟶ D}
    (hf : f ≫ p = p') {F : nerve J ⟶ D} {F' : nerve J ⟶ D'} {T : J ⥤ L} {T' : J ⥤ L'} {I : L' ⥤ L}
    {s : nerve L ⟶ D} {s' : nerve L' ⟶ D'} {θ : nerveToHo ⋙ mapHo F ≅ T ⋙ nerveToHo ⋙ mapHo s}
    (hθ : IsRealized p θ) {θ' : nerveToHo ⋙ mapHo F' ≅ T' ⋙ nerveToHo ⋙ mapHo s'}
    (hθ' : IsRealized p' θ') {β : nerveToHo ⋙ mapHo (s' ≫ f) ≅ I ⋙ nerveToHo ⋙ mapHo s}
    (hβ : IsRealized p β) (α : T ⟶ T' ⋙ I)
    (hα : nerveHomotopy α ≫ s ≫ p = fst _ _ ≫ nerveMap T ≫ s ≫ p) :
    ∃ a, AreComponents (F := F) (G := F' ≫ f) p a ∧ ∀ q,
      a (nerveEquiv.symm q) ≫ (mapHo f).map (θ'.hom.app q) ≫ β.hom.app (T'.obj q) =
        θ.hom.app q ≫ (mapHo s).map (nerveToHo.map (α.app q)) := by
  obtain ⟨a, ha, haθ⟩ := hθ
  obtain ⟨a', ha', haθ'⟩ := hθ'
  obtain ⟨b, hb, hbβ⟩ := hβ
  have h₀ : ι₀ ≫ nerveHomotopy α ≫ s = nerveMap T ≫ s := ι₀_nerveHomotopy_assoc α s
  have h₁ : ι₁ ≫ nerveHomotopy α ≫ s = nerveMap (T' ⋙ I) ≫ s := ι₁_nerveHomotopy_assoc α s
  obtain ⟨c, hc, hcα⟩ : ∃ c, AreComponents (F := nerveMap T ≫ s)
      (G := nerveMap T' ≫ nerveMap I ≫ s) p c ∧ ∀ q, c (nerveEquiv.symm q) ≫
        eqToHom (mk_nerveMap_app (T' ⋙ I) s q) =
          eqToHom (mk_nerveMap_app T s q) ≫ (mapHo s).map (nerveToHo.map (α.app q)) :=
    ⟨_, ⟨nerveHomotopy α ≫ s, h₀, h₁, (Category.assoc _ _ _).trans (hα.trans
      (congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _).symm)), fun _ => rfl⟩,
      homMk_nerveHomotopy α s h₀ h₁⟩
  obtain ⟨b₁, hb₁, -, hbb⟩ := (hb.whisker (nerveMap T')).exists_inv hp
  obtain ⟨a₁, ha₁, -, haa⟩ := (ha'.map f hf).exists_inv hp
  refine ⟨_, ((ha.comp hp hc).comp hp hb₁).comp hp ha₁, fun q => ?_⟩
  let x : (nerve J) _⦋0⦌ := nerveEquiv.symm q
  have e₁ : a₁ x ≫ (mapHo f).map (θ'.hom.app q) =
      eqToHom (congrArg (mapHo f).obj (mk_nerveMap_app T' s' q)) := by
    refine (congrArg (a₁ x ≫ ·) ((congrArg (mapHo f).map (haθ' q).symm).trans
      ((mapHo f).map_comp _ _))).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) (haa x)).trans ((Category.id_comp _).trans (eqToHom_map _ _))
  have e₂ := eqToHom_comp_of_eq b (show (nerveMap T').app (op ⦋0⦌) x =
    nerveEquiv.symm (T'.obj q) from ComposableArrows.ext₀ rfl)
      (congrArg (mapHo f).obj (mk_nerveMap_app T' s' q))
  refine comp_comp_eq (b := b ((nerveMap T').app (op ⦋0⦌) x))
    (j := eqToHom (mk_nerveMap_app (T' ⋙ I) s q)) e₁ ?_ (hbb x) (hcα q) (haθ q)
  refine (congrArg (_ ≫ ·) (hbβ (T'.obj q)).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e₂).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))))
  exact eqToHom_trans _ _

end Functors

end SatakeTheory.MainEquivalence
