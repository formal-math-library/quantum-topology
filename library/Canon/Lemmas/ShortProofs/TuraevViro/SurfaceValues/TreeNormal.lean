/-
The normal graphs on a tree sphere.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeCut
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeSpine
import Canon.Lemmas.StringNet.ExtendedReorient

/-!
# Normal graphs on a tree sphere

A graph on a tree sphere is normal when its strands across the tree edges are coloured by the
unit object and the vertex of every disc is invertible.  Modulo what the plaquettes of the
vertices other than the root kill, every graph is a normal graph with given colours and a single
free vertex, in the 2-cell.

## Main definitions

* `IsNormalGraph`: normal graphs.
* `rootPlane`: the graphs with a free vertex in the 2-cell, a linear map.

## Main results

* `IsNormalGraph.isIso_wordValue`: the value along the word of a normal graph is invertible.
* `exists_isNormalGraph`, `iSup_ker_sup_range_rootPlane`: normal graphs are enough.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

section Signed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- Every isomorphism of signed strands comes from one of the colours. -/
theorem exists_signedHom_eq : ∀ (b : Bool) {P Q : C} (θ : signed b P ≅ signed b Q),
    ∃ g : P ≅ Q, signedHom b g = θ.hom
  | true, _, _, θ => ⟨θ, rfl⟩
  | false, P, Q, θ => by
    obtain ⟨f, hf⟩ := rightAdjointMate_surjective (C := C) θ.inv
    obtain ⟨f', hf'⟩ := rightAdjointMate_surjective (C := C) θ.hom
    refine ⟨⟨f, f', ?_, ?_⟩, hf'⟩
    · apply rightAdjointMate_injective
      rw [comp_rightAdjointMate, rightAdjointMate_id, hf, hf']
      exact θ.hom_inv_id
    · apply rightAdjointMate_injective
      rw [comp_rightAdjointMate, rightAdjointMate_id, hf, hf']
      exact θ.inv_hom_id

/-- Every object is a signed strand. -/
theorem exists_signed_iso (b : Bool) (W : C) : ∃ Z : C, Nonempty (signed b Z ≅ W) := by
  cases b
  · have aux : ∀ P : C, ExactPairing P W → Nonempty ((Pᘁ : C) ≅ W) :=
      fun P i => ⟨rightDualIso HasRightDual.exact i⟩
    exact ⟨HasLeftDual.leftDual W, aux _ HasLeftDual.exact⟩
  · exact ⟨W, ⟨Iso.refl _⟩⟩

/-- The strand coloured by the unit object is the unit object for both signs. -/
theorem nonempty_signed_unit_iso (b : Bool) : Nonempty (signed b (𝟙_ C) ≅ 𝟙_ C) := by
  cases b
  · have aux : ∀ P : C, ExactPairing P (𝟙_ C) → Nonempty ((Pᘁ : C) ≅ 𝟙_ C) :=
      fun P i => ⟨rightDualIso HasRightDual.exact i⟩
    exact aux (𝟙_ C) inferInstance
  · exact ⟨Iso.refl _⟩

/-- A strand that is the unit object is coloured by it. -/
theorem nonempty_iso_unit_of_signed (b : Bool) {Z : C} (θ : signed b Z ≅ 𝟙_ C) :
    Nonempty (Z ≅ 𝟙_ C) :=
  let ⟨g, _⟩ := exists_signedHom_eq b (θ ≪≫ (nonempty_signed_unit_iso b).some.symm)
  ⟨g⟩

omit [RigidCategory C] in
/-- The evaluation of a pairing of an object isomorphic to the unit object is invertible. -/
theorem isIso_evaluation_of_iso_unit {A' A : C} [ExactPairing A' A] (u : A' ≅ 𝟙_ C) :
    IsIso (ε_ A' A) := by
  let _ : HasRightDual A' := ⟨A⟩
  let _ : HasRightDual (𝟙_ C) := ⟨𝟙_ C⟩
  have h : (A : C) ◁ u.inv ≫ ε_ A' A = (u.invᘁ) ▷ 𝟙_ C ≫ ε_ (𝟙_ C) (𝟙_ C) :=
    (rightAdjointMate_comp_evaluation u.inv).symm
  have h1 : IsIso (u.invᘁ) :=
    ⟨u.homᘁ, by rw [← comp_rightAdjointMate, u.hom_inv_id, rightAdjointMate_id],
      by rw [← comp_rightAdjointMate, u.inv_hom_id, rightAdjointMate_id]⟩
  have h2 : IsIso (ε_ (𝟙_ C) (𝟙_ C)) := by
    show IsIso (ρ_ (𝟙_ C)).hom
    infer_instance
  have h3 : IsIso ((A : C) ◁ u.inv ≫ ε_ A' A) := by
    rw [h]
    exact IsIso.comp_isIso' inferInstance h2
  exact IsIso.of_isIso_comp_left ((A : C) ◁ u.inv) (ε_ A' A)

variable [Preadditive C] {ι : Type t}

omit [RigidCategory C] in
/-- The projection of a word with one side is invertible. -/
theorem isIso_sideTo [RightRigidCategory C] (A : ι → C) {d : ι} {l : List ι} (hl : l = [d]) :
    IsIso (sideTo A d l) := by
  subst hl
  rw [sideTo, dif_pos rfl]
  infer_instance

end Signed

section Normal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D} {Y : F → Option (Center C)} {f₀ : F} {T : TreeShape}

/-- A graph on a tree sphere with the unit object on the tree edges and invertible vertices in
the discs. -/
structure IsNormalGraph (o : Orientation M) (base : F → D) (Y : F → Option (Center C)) (f₀ : F)
    (T : TreeShape) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) : Prop where
  unit : ∀ j ∈ T.spikes (⇑(M.rot⁻¹ * M.flip)) (base f₀), Nonempty (X (M.edge j) ≅ 𝟙_ C)
  side : ∀ i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀),
    IsIso (ψ (M.face (M.flip i)) ≫
      sideTo (leg M o X) (M.flip i) (walk M (base (M.face (M.flip i)))))

variable (h : IsTreeSphere M base Y f₀ T)

include h in
/-- **The value along the word of a normal graph is invertible.** -/
theorem IsNormalGraph.isIso_wordValue {X : E → C}
    {ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f}
    (hn : IsNormalGraph o base Y f₀ T X ψ) :
    IsIso (wordValue h (leafMate M o base Y X ψ) (pairTo o X)) := by
  have hv : IsIso (T.value (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
      (leafMate M o base Y X ψ) (pairTo o X) 0 (base f₀) (G := 𝟙_ C) (𝟙 _)) := by
    refine T.isIso_value _ _ 0 (base f₀) (fun i hi => ?_) M.flip h.paired (fun j hj => ?_) _
      (IsIso.id (𝟙_ C))
    · have := hn.side i hi
      obtain ⟨inst, he⟩ := exists_exactPairing_pairTo o X i
      show IsIso (mateThrough (yd := HasRightDual.rightDual (discSource (Y (M.face (M.flip i)))))
        (pairTo o X i (M.flip i)) _)
      rw [he]
      exact @isIso_mateThrough C _ _ _ _ _ _ _ inst _ this
    · obtain ⟨inst, he⟩ := exists_exactPairing_pairTo o X j
      obtain ⟨g⟩ := hn.unit j hj
      rw [he]
      exact @isIso_evaluation_of_iso_unit C _ _ _ _ inst
        ((signedIso (o.1 (M.flip j)) (eqToIso (congrArg X (M.edge_flip_eq j)) ≪≫ g)) ≪≫
          (nonempty_signed_unit_iso _).some)
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' hv inferInstance)

omit [PivotalCategoryB C] in
include h in
/-- There is a normal graph. -/
theorem exists_isNormalGraph (o : Orientation M) :
    ∃ (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f),
      IsNormalGraph o base Y f₀ T X ψ := by
  have hX : ∀ e, ∃ Z : C, (∀ i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀), M.edge i = e →
        Nonempty (signed (o.1 (M.flip i)) Z ≅ discSource (Y (M.face (M.flip i))))) ∧
      ((∀ i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀), M.edge i ≠ e) →
        Nonempty (Z ≅ 𝟙_ C)) := by
    intro e
    by_cases hl : ∃ i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀), M.edge i = e
    · obtain ⟨i, hi, rfl⟩ := hl
      obtain ⟨Z, hZ⟩ := exists_signed_iso (o.1 (M.flip i)) (discSource (Y (M.face (M.flip i))))
      refine ⟨Z, fun i' hi' he => ?_, fun hno => absurd rfl (hno i hi)⟩
      obtain rfl := (h.edge_leaf hi he).1 hi'
      exact hZ
    · exact ⟨𝟙_ C, fun i hi he => absurd ⟨i, hi, he⟩ hl, fun _ => ⟨Iso.refl _⟩⟩
  choose X hX₁ hX₂ using hX
  have hψ : ∀ f, ∃ φ : discSource (Y f) ⟶ boundaryWord M o base X f,
      ∀ i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀), M.face (M.flip i) = f →
        IsIso (φ ≫ sideTo (leg M o X) (M.flip i) (walk M (base f))) := by
    intro f
    by_cases hf : f = f₀
    · exact ⟨0, fun i hi he => absurd (he.trans hf) (h.face_flip_ne hi)⟩
    obtain ⟨i, hi, rfl⟩ := h.covered f hf
    obtain ⟨θ⟩ := hX₁ (M.edge i) i hi rfl
    have := isIso_sideTo (leg M o X) (h.disc i hi)
    refine ⟨θ.inv ≫ eqToHom (congrArg (fun e => signed (o.1 (M.flip i)) (X e))
      (M.edge_flip_eq i).symm) ≫
        inv (sideTo (leg M o X) (M.flip i) (walk M (base (M.face (M.flip i))))), fun i' hi' he => ?_⟩
    obtain rfl := h.face_flip_injective hi' hi he
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    infer_instance
  choose ψ hψ using hψ
  exact ⟨X, ψ, fun j hj => hX₂ _ fun i hi he => (h.edge_leaf hi he.symm).2 hj,
    fun i hi => hψ _ i hi rfl⟩

omit [PivotalCategoryB C] in
open Classical in
include h in
/-- Two normal graphs differ in the vertex in the 2-cell only. -/
theorem IsNormalGraph.exists_extendedMk_eq {X X' : E → C}
    {ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f}
    {ψ' : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X' f}
    (hn : IsNormalGraph o base Y f₀ T X ψ) (hn' : IsNormalGraph o base Y f₀ T X' ψ') :
    ∃ φ : discSource (Y f₀) ⟶ boundaryWord M o base X' f₀,
      extendedMk k M o base Y X ψ = extendedMk k M o base Y X' (Function.update ψ' f₀ φ) := by
  have hg : ∀ e, ∃ ge : X e ≅ X' e, ∀ i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀),
      M.edge (M.flip i) = e → ∀ g : ∀ e', X e' ≅ X' e', g e = ge →
        (ψ (M.face (M.flip i)) ≫ sideTo (leg M o X) (M.flip i) _) ≫
            signedHom (o.1 (M.flip i)) (g (M.edge (M.flip i))) =
          ψ' (M.face (M.flip i)) ≫ sideTo (leg M o X') (M.flip i) _ := by
    intro e
    by_cases hl : ∃ i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀), M.edge i = e
    · obtain ⟨i, hi, he⟩ := hl
      obtain rfl := (M.edge_flip_eq i).trans he
      have := hn.side i hi
      have := hn'.side i hi
      obtain ⟨ge, hge⟩ := exists_signedHom_eq (o.1 (M.flip i))
        ((asIso (ψ (M.face (M.flip i)) ≫ sideTo (leg M o X) (M.flip i)
          (walk M (base (M.face (M.flip i)))))).symm ≪≫
        asIso (ψ' (M.face (M.flip i)) ≫ sideTo (leg M o X') (M.flip i)
          (walk M (base (M.face (M.flip i))))))
      refine ⟨ge, fun i' hi' he' g hgg => ?_⟩
      obtain rfl : i' = i := (h.edge_leaf hi (((M.edge_flip_eq i').symm.trans he').trans
        (M.edge_flip_eq i))).1 hi'
      rw [hgg]
      refine (congrArg (_ ≫ ·) hge).trans ?_
      simp
    · obtain ⟨x, hx, hx'⟩ := h.mem_leaves_or_spikes e
      rcases hx' with hx' | hx'
      · exact absurd ⟨x, hx', hx⟩ hl
      · subst hx
        exact ⟨(hn.unit x hx').some ≪≫ (hn'.unit x hx').some.symm,
          fun i hi he => absurd ⟨i, hi, (M.edge_flip_eq i).symm.trans he⟩ hl⟩
  choose g hg using hg
  refine ⟨ψ f₀ ≫ listMap (fun d => signedHom (o.1 d) (g (M.edge d))) (walk M (base f₀)),
    (extendedMk_comp_signedHom k o base Y g ψ).trans (congrArg _ (funext fun f => ?_))⟩
  by_cases hf : f = f₀
  · subst hf
    rw [Function.update_self]
  rw [Function.update_of_ne hf]
  obtain ⟨i, hi, rfl⟩ := h.covered f hf
  have := isIso_sideTo (leg M o X') (h.disc i hi)
  rw [← cancel_mono (sideTo (leg M o X') (M.flip i) (walk M (base (M.face (M.flip i))))),
    Category.assoc, listMap_sideTo, ← Category.assoc]
  exact hg _ i hi rfl g rfl

variable (k) in
open Classical in
/-- The classes of the graphs with a free vertex in the 2-cell. -/
def rootPlane [MonoidalPreadditive C] [MonoidalLinear k C]
    (h : IsTreeSphere M base Y f₀ T) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    (𝟙_ C ⟶ boundaryWord M o base X f₀) →ₗ[k] extendedSpace k C M o base Y where
  toFun φ := extendedMk k M o base Y X
    (Function.update ψ f₀ (eqToHom (congrArg discSource h.ordinary) ≫ φ))
  map_add' φ φ' := extendedMk_add f₀
    (fun f hf => ⟨by rw [Function.update_of_ne hf, Function.update_of_ne hf],
      by rw [Function.update_of_ne hf, Function.update_of_ne hf]⟩)
    (by
      rw [Function.update_self, Function.update_self, Function.update_self]
      exact Preadditive.comp_add _ _ _ _ _ _)
  map_smul' c φ := extendedMk_smul f₀ c
    (fun f hf => by rw [Function.update_of_ne hf, Function.update_of_ne hf])
    (by
      rw [Function.update_self, Function.update_self]
      exact Linear.comp_smul _ _ _ _ _ _)

omit [PivotalCategoryB C] in
include h in
/-- The disc of a leaf gives its colour to the strand. -/
theorem exists_isIso_side {X : E → C}
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) {i : D}
    (hi : i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀)) :
    ∃ (X' : E → C) (ψ' : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X' f),
      extendedMk k M o base Y X ψ = extendedMk k M o base Y X' ψ' ∧
      (∀ e, e ≠ M.edge i → X' e = X e) ∧
      IsIso (ψ' (M.face (M.flip i)) ≫ sideTo (leg M o X') (M.flip i) _) ∧
      ∀ i' ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀), i' ≠ i →
        IsIso (ψ (M.face (M.flip i')) ≫ sideTo (leg M o X) (M.flip i') _) →
        IsIso (ψ' (M.face (M.flip i')) ≫ sideTo (leg M o X') (M.flip i') _) := by
  classical
  let B : D → C := Function.update (leg M o X) (M.flip i) (discSource (Y (M.face (M.flip i))))
  have hB : B (M.flip i) = discSource (Y (M.face (M.flip i))) := Function.update_self _ _ _
  have hB' : ∀ d, d ≠ M.flip i → B d = leg M o X d := fun d hd => Function.update_of_ne hd _ _
  let w : ∀ d, leg M o X d ⟶ B d := fun d =>
    if hd : d = M.flip i then 0 else eqToHom (hB' d hd).symm
  let u : ∀ d, B d ⟶ leg M o X d := fun d =>
    if hd : d = M.flip i then eqToHom (by rw [hd]; exact hB) ≫
      (ψ (M.face (M.flip i)) ≫ sideTo (leg M o X) (M.flip i) _) ≫
        eqToHom (congrArg (leg M o X) hd.symm)
    else eqToHom (hB' d hd)
  have hu : u (M.flip i) = eqToHom hB ≫
      (ψ (M.face (M.flip i)) ≫ sideTo (leg M o X) (M.flip i) _) := by simp [u]
  have hwu : ∀ d, d ≠ M.flip i → w d ≫ u d = 𝟙 _ := fun d hd => by simp [w, u, hd]
  have hc : ∀ f, ∃ c : discSource (Y f) ⟶ listObj B (walk M (base f)),
      c ≫ listMap u _ = ψ f ∧
      (f ≠ M.face (M.flip i) → c = ψ f ≫ listMap w _) ∧
      (f = M.face (M.flip i) → IsIso (c ≫ sideTo B (M.flip i) (walk M (base f)))) := by
    intro f
    by_cases hf : f = M.face (M.flip i)
    · subst hf
      have := isIso_sideTo B (h.disc i hi)
      have := isIso_sideTo (leg M o X) (h.disc i hi)
      refine ⟨eqToHom hB.symm ≫ inv (sideTo B (M.flip i) _), ?_, fun hne => absurd rfl hne,
        fun _ => ?_⟩
      · rw [← cancel_mono (sideTo (leg M o X) (M.flip i) (walk M (base (M.face (M.flip i))))),
          Category.assoc, listMap_sideTo, hu]
        simp
      · simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        infer_instance
    · refine ⟨ψ f ≫ listMap w _, ?_, fun _ => rfl, fun he => absurd he hf⟩
      rw [Category.assoc, ← listMap_comp, listMap_congr (g' := fun d => 𝟙 (leg M o X d)),
        listMap_id, Category.comp_id]
      intro d hd
      refine hwu d fun he => hf ?_
      rw [← (mem_walk_base_iff M h.face_base f d).1 hd, he]
  choose c hc₁ hc₂ hc₃ using hc
  obtain ⟨X', hX, θ, v, heq, hv₀, hv⟩ := exists_extendedMk_eq_of_factor (k := k) (o := o)
    (Y := Y) X c u (M.flip i) (eqToHom hB) _ hu
  refine ⟨X', fun f => c f ≫ listMap v _, ?_, fun e he => hX e (M.edge_flip_eq i ▸ he), ?_,
    fun i' hi' hne hiso => ?_⟩
  · rw [← heq]
    simp only [hc₁]
  · rw [Category.assoc, listMap_sideTo, ← Category.assoc, hv₀]
    have := hc₃ _ rfl
    infer_instance
  · have hface : M.face (M.flip i') ≠ M.face (M.flip i) :=
      fun he => hne (h.face_flip_injective hi' hi he)
    have hd : M.flip i' ≠ M.flip i := fun he => hne (M.flip.injective he)
    have hedge : M.edge (M.flip i') ≠ M.edge (M.flip i) := by
      rw [M.edge_flip_eq, M.edge_flip_eq]
      exact fun he => hne ((h.edge_leaf hi he).1 hi')
    rw [Category.assoc, listMap_sideTo, hc₂ _ hface, Category.assoc,
      ← Category.assoc (listMap w _), listMap_sideTo, Category.assoc, hv _ hedge,
      reassoc_of% (hwu _ hd), ← Category.assoc]
    infer_instance

variable [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C]

include h in
/-- **Normal graphs are enough.** -/
theorem iSup_ker_sup_range_rootPlane {X₀ : E → C}
    {ψ₀ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X₀ f}
    (hn₀ : IsNormalGraph o base Y f₀ T X₀ ψ₀) :
    (⨆ p : {p : V // p ≠ M.vert (base f₀)},
        LinearMap.ker (extendedPlaquette k M o base Y p.1)) ⊔
      LinearMap.range (rootPlane k h X₀ ψ₀) = ⊤ := by
  classical
  set R := ⨆ p : {p : V // p ≠ M.vert (base f₀)},
    LinearMap.ker (extendedPlaquette k M o base Y p.1) with hR
  have hcut : ∀ (l l₂ : List D), T.spikes (⇑(M.rot⁻¹ * M.flip)) (base f₀) = l ++ l₂ →
      ∀ (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f),
        ∃ (X' : E → C) (ψ' : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X' f),
          extendedMk k M o base Y X ψ - extendedMk k M o base Y X' ψ' ∈ R ∧
            ∀ j ∈ l, Nonempty (X' (M.edge j) ≅ 𝟙_ C) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact fun _ _ X ψ => ⟨X, ψ, by simp, fun _ hj => absurd hj List.not_mem_nil⟩
    | append_singleton l j ih =>
      intro l₂ he X ψ
      rw [List.append_assoc, List.singleton_append] at he
      obtain ⟨X₁, ψ₁, hm₁, hu₁⟩ := ih _ he X ψ
      obtain ⟨hne, hl⟩ := h.vert_spike_ne he
      have hp : M.vert (M.flip j) ≠ M.vert (base f₀) :=
        (h.far_iff _).1 (List.mem_map.2 ⟨j, he ▸ List.mem_append_right _ List.mem_cons_self, rfl⟩)
      obtain ⟨X₂, ψ₂, hm₂, ⟨θ⟩, hkeep⟩ := exists_sub_mem_ker_extendedPlaquette k o h.face_base
        (d₀ := M.flip j) (by rwa [M.flip_flip]) X₁ ψ₁
      refine ⟨X₂, ψ₂, ?_, fun x hx => ?_⟩
      · rw [← sub_add_sub_cancel _ (extendedMk k M o base Y X₁ ψ₁)]
        exact R.add_mem hm₁ (Submodule.mem_iSup_of_mem
          (⟨M.vert (M.flip j), hp⟩ : {p : V // p ≠ M.vert (base f₀)}) hm₂)
      · rcases List.mem_append.1 hx with hx | hx
        · have hends : ∀ d, M.edge d = M.edge x → M.vert d ≠ M.vert (M.flip j) := fun d hd => by
            rcases (M.edge_eq_iff x d).1 hd.symm with hd' | hd' <;> rw [hd']
            exacts [(hl x hx).1, (hl x hx).2]
          have hxj : M.edge x ≠ M.edge (M.flip j) := fun he' =>
            hends (M.flip j) he'.symm rfl
          exact ⟨(hkeep _ hxj hends).some ≪≫ (hu₁ x hx).some⟩
        · rw [List.mem_singleton.1 hx, ← M.edge_flip_eq j]
          exact nonempty_iso_unit_of_signed _ θ
  have hleaf : ∀ (l : List D), (∀ i ∈ l, i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀)) → l.Nodup →
      ∀ (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f),
      (∀ j ∈ T.spikes (⇑(M.rot⁻¹ * M.flip)) (base f₀), Nonempty (X (M.edge j) ≅ 𝟙_ C)) →
        ∃ (X' : E → C) (ψ' : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X' f),
          extendedMk k M o base Y X ψ = extendedMk k M o base Y X' ψ' ∧
          (∀ j ∈ T.spikes (⇑(M.rot⁻¹ * M.flip)) (base f₀), Nonempty (X' (M.edge j) ≅ 𝟙_ C)) ∧
          ∀ i ∈ l, IsIso (ψ' (M.face (M.flip i)) ≫ sideTo (leg M o X') (M.flip i) _) := by
    intro l
    induction l with
    | nil => exact fun _ _ X ψ hu => ⟨X, ψ, rfl, hu, fun _ hi => absurd hi List.not_mem_nil⟩
    | cons i l ih =>
      intro hl hnd X ψ hu
      obtain ⟨hni, hnd⟩ := List.nodup_cons.1 hnd
      obtain ⟨X₁, ψ₁, he₁, hu₁, hs₁⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hnd X ψ hu
      obtain ⟨X₂, ψ₂, he₂, hX, hside, hkeep⟩ :=
        exists_isIso_side (k := k) h ψ₁ (hl i List.mem_cons_self)
      refine ⟨X₂, ψ₂, he₁.trans he₂, fun j hj => ?_, fun x hx => ?_⟩
      · rw [hX _ fun he => (h.edge_leaf (hl i List.mem_cons_self) he).2 hj]
        exact hu₁ j hj
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hside
        · exact hkeep x (hl x (List.mem_cons_of_mem _ hx)) (fun he => hni (he ▸ hx)) (hs₁ x hx)
  refine eq_top_iff.2 ?_
  rw [← span_range_extendedMk (k := k) (M := M) (o := o) (base := base) (Y := Y),
    Submodule.span_le]
  rintro _ ⟨⟨X, ψ⟩, rfl⟩
  obtain ⟨X₁, ψ₁, hm, hu⟩ :=
    hcut (T.spikes (⇑(M.rot⁻¹ * M.flip)) (base f₀)) [] (List.append_nil _).symm X ψ
  obtain ⟨X₂, ψ₂, he, hu₂, hs₂⟩ := hleaf _ (fun i hi => hi) h.nodup_leaves X₁ ψ₁ hu
  obtain ⟨φ, hφ⟩ := IsNormalGraph.exists_extendedMk_eq (k := k) h ⟨hu₂, hs₂⟩ hn₀
  show extendedMk k M o base Y X ψ ∈ _
  rw [← sub_add_cancel (extendedMk k M o base Y X ψ) (extendedMk k M o base Y X₁ ψ₁)]
  refine Submodule.add_mem_sup hm ⟨eqToHom (congrArg discSource h.ordinary).symm ≫ φ, ?_⟩
  rw [he, hφ]
  exact congrArg (fun m => extendedMk k M o base Y X₀ (Function.update ψ₀ f₀ m))
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ φ) (eqToHom_trans _ _)).trans (Category.id_comp φ)))

end Normal

end ShortProofs.TuraevViroExtended
