import Canon.Lemmas.InfinityCat.MarkedDescent.LeftFibrationSections
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra
import Canon.Lemmas.SatakeTheory.Existence.Proofs.CechParts
import Canon.Lemmas.SatakeTheory.Existence.Proofs.DiscreteFunctors
import Canon.Lemmas.SSet.LoopSpacesDiscrete

/-!
# Descent of sections of a left fibration with discrete spaces of sections

Let `p` be a left fibration over `K` and `f : U ⟶ K` a left fibration that is surjective on
vertices.  If the spaces of sections of `p` over the fibre powers of `f` are discrete, so is the
space of sections over `K`, and its components are the components of the space of sections over `U`
whose two restrictions to pairs agree.

## Main definitions and results

* `SatakeTheory.SpheresBound X`: spheres of positive dimension in `X` bound.
* `SatakeTheory.descends_sections_of_spheresBound`: descent.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (sectionsOver restriction sectionFamily)
open DerivedGeometry (fibrePowerObj)

noncomputable section

namespace SatakeTheory

variable {X Y : SSet.{u}}

/-- A full part of a Kan complex is injective on components. -/
theorem injective_mapπ₀_fullSubcomplex_ι [KanComplex X] (T : Set (X _⦋0⦌)) :
    Function.Injective (mapπ₀ (InfinityCat.fullSubcomplex X T).ι) := fun a b h => by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := π₀.mk_surjective b
  obtain ⟨e⟩ := exists_edge_of_π₀_eq h
  exact π₀.sound (Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e
    ((vertex_mem_fullSubcomplex_iff _).1 x.2) ((vertex_mem_fullSubcomplex_iff _).1 y.2)⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))

/-- A map with a retraction is injective on components. -/
theorem injective_mapπ₀_of_retract {i : X ⟶ Y} {r : Y ⟶ X} (h : i ≫ r = 𝟙 X) :
    Function.Injective (mapπ₀ i) :=
  Function.LeftInverse.injective (g := mapπ₀ r) fun a => by
    rw [← mapπ₀_comp_apply, h, mapπ₀_id_apply]

variable (X) in
/-- Spheres of positive dimension bound. -/
def SpheresBound : Prop :=
  ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{u}) ⟶ X), ∃ σ : Δ[n + 2] ⟶ X, ∂Δ[n + 2].ι ≫ σ = β

namespace SpheresBound

theorem of_retract {i : X ⟶ Y} {r : Y ⟶ X} (h : i ≫ r = 𝟙 X) (hY : SpheresBound Y) :
    SpheresBound X := fun n β => by
  obtain ⟨σ, hσ⟩ := hY n (β ≫ i)
  exact ⟨σ ≫ r, by rw [reassoc_of% hσ, h, Category.comp_id]⟩

theorem of_homotopy [KanComplex X] {i : X ⟶ Y} {r : Y ⟶ X} (H : SSet.Homotopy (i ≫ r) (𝟙 X))
    (hY : SpheresBound Y) : SpheresBound X := fun n β => by
  obtain ⟨σ, hσ⟩ := hY n (β ≫ i)
  obtain ⟨H'⟩ := InfinityCat.nonempty_homotopy_precomp β H
    (show β ≫ i ≫ r = ∂Δ[n + 2].ι ≫ σ ≫ r by rw [reassoc_of% hσ]) (Category.comp_id β)
  obtain ⟨τ, hτ, -⟩ := exists_homotopy_extension_of_mono ∂Δ[n + 2].ι (σ ≫ r) H'
  exact ⟨τ, hτ⟩

/-- A full part of a simplicial set with this property has it. -/
theorem fullSubcomplex (hX : SpheresBound X) (T : Set (X _⦋0⦌)) :
    SpheresBound (InfinityCat.fullSubcomplex X T : SSet.{u}) := fun n β => by
  obtain ⟨σ, hσ⟩ := hX n (β ≫ (InfinityCat.fullSubcomplex X T).ι)
  have hT : ∀ y, σ.app _ y ∈ T := fun y => by
    have hy : y ∈ (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (n + 2) (by omega)]
      exact Set.mem_univ _
    have h := congrArg (fun f : (∂Δ[n + 2] : SSet.{u}) ⟶ X => f.app _ ⟨y, hy⟩) hσ
    exact Set.mem_of_eq_of_mem h ((vertex_mem_fullSubcomplex_iff _).1 (β.app _ ⟨y, hy⟩).2)
  refine ⟨Subcomplex.lift σ (range_le_fullSubcomplex _ hT),
    (cancel_mono (InfinityCat.fullSubcomplex X T).ι).1 ?_⟩
  rw [Category.assoc, Subcomplex.lift_ι, hσ]

/-- A map with a retraction is fully faithful if spheres of positive dimension bound in its
target. -/
theorem isFullyFaithful_of_retract [KanComplex X] [KanComplex Y] {i : X ⟶ Y} {r : Y ⟶ X}
    (h : i ≫ r = 𝟙 X) (hY : SpheresBound Y) : InfinityCat.IsFullyFaithful i := by
  let T : Set (Y _⦋0⦌) := {y | ∃ x, π₀.mk (i.app _ x) = π₀.mk y}
  let j := (InfinityCat.fullSubcomplex Y T).ι
  have := InfinityCat.kanComplex_fullSubcomplex T
  let i' : X ⟶ (InfinityCat.fullSubcomplex Y T : SSet.{u}) :=
    Subcomplex.lift i (range_le_fullSubcomplex _ fun x => ⟨x, rfl⟩)
  have hi : i' ≫ j = i := Subcomplex.lift_ι _ _
  have hw : HigherCat.IsWeakEquivalence i' := by
    refine isWeakEquivalence_of_bijective_mapπ₀ (hY.of_retract h) (hY.fullSubcomplex T)
      ⟨injective_mapπ₀_of_retract (r := j ≫ r) (by rw [reassoc_of% hi, h]), fun b => ?_⟩
    obtain ⟨y, rfl⟩ := π₀.mk_surjective b
    obtain ⟨x, hx⟩ := (vertex_mem_fullSubcomplex_iff _).1 y.2
    exact ⟨π₀.mk x, injective_mapπ₀_fullSubcomplex_ι T hx⟩
  rw [← hi]
  exact isFullyFaithful_comp_of_quasicategory
    ((isEquivalence_iff_isWeakEquivalence i').2 hw).isFullyFaithful
    (isFullyFaithful_fullSubcomplex_ι T)

end SpheresBound

section Sections

variable {K U C D : SSet.{u}} {p : X ⟶ K}

/-- The sections of a left fibration over a map are the maps over it. -/
theorem exists_iso_mapOver_of_eq (hp : leftFibrations p) {v w : C ⟶ K} (h : v = w) :
    ∃ θ : sectionsOver p v ≅ mapOver w p, C ◁ θ.hom ≫ mapOver.ev w p =
      sectionFamily p (fst C Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) := by
  subst h
  exact MarkedPair.exists_iso_mapOver hp v

/-- Restriction of sections is composition. -/
theorem restriction_comp_iso {v w : C ⟶ K} {v' w' : D ⟶ K} {θ : sectionsOver p v ⟶ mapOver w p}
    {θ' : sectionsOver p v' ⟶ mapOver w' p}
    (hθ : C ◁ θ ≫ mapOver.ev w p =
      sectionFamily p (fst C Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0))
    (hθ' : D ◁ θ' ≫ mapOver.ev w' p =
      sectionFamily p (fst D Δ[0] ≫ v') (stdSimplex.obj₀Equiv.symm 0))
    (r : D ⟶ C) (h : r ≫ v = v') (h' : r ≫ w = w') :
    restriction p r h ≫ θ' = θ ≫ mapOver.precomp r h' p := by
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hθ', MarkedPair.restriction_family,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, hθ]

/-- **Descent of sections with discrete spaces of sections.** -/
theorem descends_sections_of_spheresBound [Quasicategory K] (hp : leftFibrations p) {f : U ⟶ K}
    (hf : leftFibrations f) (hsurj : ∀ z : K _⦋0⦌, ∃ u, f.app _ u = z)
    (hfill : ∀ m, SpheresBound (mapOver (fibrePowerObj.image f m) p)) :
    SpheresBound (mapOver (𝟙 K) p) ∧
      Function.Injective (mapπ₀ (mapOver.precomp f (Category.comp_id f) p)) ∧
      ∀ x, mapπ₀ (mapOver.precomp (fibreMember f ⦋1⦌ 0) (fibreMember_comp f _ _) p) x =
          mapπ₀ (mapOver.precomp (fibreMember f ⦋1⦌ 1) (fibreMember_comp f _ _) p) x →
        ∃ s, mapπ₀ (mapOver.precomp f (Category.comp_id f) p) s = x := by
  obtain ⟨θK, hθK⟩ := exists_iso_mapOver_of_eq hp (rfl : 𝟙 K = 𝟙 K)
  obtain ⟨θ, hθ⟩ := exists_iso_mapOver_of_eq hp (Category.comp_id f)
  choose θm hθm using fun m =>
    exists_iso_mapOver_of_eq hp (Category.comp_id (fibrePowerObj.image f m))
  have hKan : ∀ {C : SSet.{u}} (v : C ⟶ K), KanComplex (sectionsOver p v) := fun v => by
    obtain ⟨e, -⟩ := MarkedPair.exists_iso_mapOver hp v
    have := hp.kanComplex_mapOver v
    exact HigherCat.kanComplex_of_isIso e.hom
  have := hKan (𝟙 K)
  have := hKan (f ≫ 𝟙 K)
  have := fun m => hKan (fibrePowerObj.image f m ≫ 𝟙 K)
  let R := restriction p f (rfl : f ≫ 𝟙 K = f ≫ 𝟙 K)
  let R' (m : SimplexCategory) (a : Fin (m.len + 1)) :=
    restriction p (fibreMember f m a) (fibreMember_comp_comp f _ _ (𝟙 K))
  have hR : R ≫ θ.hom = θK.hom ≫ mapOver.precomp f (Category.comp_id f) p :=
    restriction_comp_iso hθK hθ f rfl _
  have hR' : ∀ m a, R' m a ≫ (θm m).hom =
      θ.hom ≫ mapOver.precomp (fibreMember f m a) (fibreMember_comp f _ _) p := fun m a =>
    restriction_comp_iso hθ (hθm m) _ _ _
  let Q : Set ((sectionsOver p (f ≫ 𝟙 K) : SSet.{u}) _⦋0⦌) :=
    {x | π₀.mk ((R' ⦋1⦌ 0).app _ x) = π₀.mk ((R' ⦋1⦌ 1).app _ x)}
  have hfill' : ∀ m, SpheresBound (sectionsOver p (fibrePowerObj.image f m ≫ 𝟙 K)) := fun m =>
    (hfill m).of_retract (θm m).hom_inv_id
  have hdiag : ∀ m, R' m 0 ≫ restriction p (fibreDiagonal f m)
      (by rw [← fibreMember_comp_comp f m 0, ← Category.assoc, fibreDiagonal_member,
        Category.id_comp]) = 𝟙 _ := fun m => by
    rw [MarkedPair.restriction_comp]
    exact MarkedPair.restriction_id p _
  obtain ⟨G, hG, hGe⟩ := isEquivalenceBetween_restriction_of_invariant hf hsurj
    hp.isCoCartesianFibration (v := 𝟙 K) (Q := Q)
    (fun e _ hx => (π₀.sound (e.map (R' ⦋1⦌ 0))).symm.trans
      (hx.trans (π₀.sound (e.map (R' ⦋1⦌ 1)))))
    (fun x hx => by
      obtain ⟨e⟩ := exists_edge_of_π₀_eq hx
      exact ⟨e, isInvertibleEdge_of_kanComplex e⟩)
    (fun m => isFullyFaithful_comp_of_quasicategory (isFullyFaithful_fullSubcomplex_ι Q)
      ((hfill' m).isFullyFaithful_of_retract (hdiag m)))
  let S : Set ((sectionsOver p (𝟙 K) : SSet.{u}) _⦋0⦌) := {s | R.app _ s ∈ Q}
  have hS : ∀ s, s ∈ S := fun s => congrArg π₀.mk
    ((restriction_restriction_app _ rfl (fibreMember_comp f ⦋1⦌ 0) rfl s).trans
      (restriction_restriction_app _ rfl (fibreMember_comp f ⦋1⦌ 1) rfl s).symm)
  let i := (InfinityCat.fullSubcomplex _ S).ι
  let j := (InfinityCat.fullSubcomplex _ Q).ι
  let l : sectionsOver p (𝟙 K) ⟶ (InfinityCat.fullSubcomplex _ S : SSet.{u}) :=
    Subcomplex.lift (𝟙 _) (range_le_fullSubcomplex _ hS)
  have hl : l ≫ i = 𝟙 _ := Subcomplex.lift_ι _ _
  have := InfinityCat.kanComplex_fullSubcomplex S
  have := InfinityCat.kanComplex_fullSubcomplex Q
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := isHomotopyEquivalence_of_isWeakEquivalence
    ((isEquivalence_iff_isWeakEquivalence G).1 hGe)
  have hf' : mapOver.precomp f (Category.comp_id f) p = θK.inv ≫ l ≫ G ≫ j ≫ θ.hom := by
    rw [reassoc_of% hG, reassoc_of% hl, hR, Iso.inv_hom_id_assoc]
  refine ⟨(SpheresBound.of_homotopy H₁ ((((hfill' ⦋0⦌).of_retract
    (hdiag ⦋0⦌)).fullSubcomplex Q).of_retract (Category.id_comp _))).of_retract hl |>.of_retract
      θK.inv_hom_id, ?_, fun x hx => ?_⟩
  · rw [hf']
    refine fun a b h => ?_
    simp only [mapπ₀_comp_apply] at h
    refine injective_mapπ₀_of_retract θK.inv_hom_id (injective_mapπ₀_of_retract hl ?_)
    have h' := congrArg (mapπ₀ g) (injective_mapπ₀_fullSubcomplex_ι Q
      (injective_mapπ₀_of_retract θ.hom_inv_id h))
    have hg : ∀ c, mapπ₀ g (mapπ₀ G c) = c := fun c => by
      rw [← mapπ₀_comp_apply, mapπ₀_eq_of_homotopy H₁, mapπ₀_id_apply]
    rwa [hg, hg] at h'
  · obtain ⟨y, hy⟩ := π₀.mk_surjective (mapπ₀ θ.inv x)
    have hyx : mapπ₀ θ.hom (π₀.mk y) = x := by
      rw [hy, ← mapπ₀_comp_apply, θ.inv_hom_id, mapπ₀_id_apply]
    have hyQ : y ∈ Q := injective_mapπ₀_of_retract (θm ⦋1⦌).hom_inv_id (by
      change mapπ₀ _ (mapπ₀ _ (π₀.mk y)) = mapπ₀ _ (mapπ₀ _ (π₀.mk y))
      rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, hR', hR', mapπ₀_comp_apply, mapπ₀_comp_apply,
        hyx, hx])
    let z : (InfinityCat.fullSubcomplex _ Q : SSet.{u}) _⦋0⦌ :=
      ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hyQ⟩
    refine ⟨mapπ₀ (g ≫ i ≫ θK.hom) (π₀.mk z), ?_⟩
    have e : (g ≫ i ≫ θK.hom) ≫ mapOver.precomp f (Category.comp_id f) p =
        (g ≫ G) ≫ j ≫ θ.hom := by
      rw [Category.assoc, Category.assoc, ← hR, Category.assoc, reassoc_of% hG]
    rw [← mapπ₀_comp_apply, e, mapπ₀_comp_apply, mapπ₀_eq_of_homotopy H₂, mapπ₀_id_apply,
      mapπ₀_comp_apply]
    exact hyx

end Sections

end SatakeTheory
