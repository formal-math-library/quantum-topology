import Canon.Models.CoherentNerve.Cube
import Canon.Models.CoherentNerve.OpenBox

universe u

namespace Canon.Models.CoherentNerve

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra SSet

/-- The nerve of a product of categories is the product of the nerves. -/
def nerveProdIso (C D : Type u) [Category.{u} C] [Category.{u} D] :
    nerve (C × D) ≅ nerve C ⊗ nerve D :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun F := (F ⋙ CategoryTheory.Prod.fst C D, F ⋙ CategoryTheory.Prod.snd C D)
      invFun x := x.1.prod' x.2
      left_inv _ := rfl
      right_inv _ := rfl }) (fun _ => rfl)

/-- Preimages of subcomplexes along an isomorphism: the inclusion of the preimage is
isomorphic, as an arrow, to the inclusion of the subcomplex. -/
def preimageArrowIso {X Y : SSet.{u}} (e : Y ≅ X) (B : X.Subcomplex) :
    Arrow.mk (B.preimage e.hom).ι ≅ Arrow.mk B.ι :=
  Arrow.isoMk
    { hom := B.fromPreimage e.hom
      inv := Subcomplex.lift (B.ι ≫ e.inv) (by
        rintro ⟨d⟩ _ ⟨x, rfl⟩
        change (e.inv.app _ ≫ e.hom.app _) x.1 ∈ B.obj _
        rw [← NatTrans.comp_app, e.inv_hom_id]
        exact x.2)
      hom_inv_id := by
        rw [← cancel_mono (B.preimage e.hom).ι]
        change B.fromPreimage e.hom ≫ B.ι ≫ e.inv = _
        rw [Subcomplex.fromPreimage_ι_assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono B.ι]
        change Subcomplex.lift (B.ι ≫ e.inv) _ ≫ (B.preimage e.hom).ι ≫ e.hom = _
        rw [Subcomplex.lift_ι_assoc, Category.assoc, e.inv_hom_id, Category.comp_id,
          Category.id_comp] }
    e
    (by
      change B.fromPreimage e.hom ≫ B.ι = (B.preimage e.hom).ι ≫ e.hom
      exact Subcomplex.fromPreimage_ι B e.hom)

/-- Anodyne extensions are stable under pulling a subcomplex back along an isomorphism. -/
theorem anodyneExtensions_preimage_ι {X Y : SSet.{u}} (e : Y ≅ X) (B : X.Subcomplex)
    (hB : anodyneExtensions B.ι) : anodyneExtensions (B.preimage e.hom).ι :=
  (anodyneExtensions.arrow_mk_iso_iff (preimageArrowIso e B)).2 hB

variable {β : Type u} (i : β)

open Classical in
/-- The `i`-coordinate of a subset of `β`: `1` if it contains `i`, `0` if not. -/
noncomputable def cubeCoord (S : Set β) : Fin 2 := if i ∈ S then 1 else 0

/-- The `i`-coordinate of `S` is `1` exactly when `i ∈ S`. -/
lemma cubeCoord_eq_one_iff (S : Set β) : cubeCoord i S = 1 ↔ i ∈ S := by
  unfold cubeCoord
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

/-- The `i`-coordinate is monotone in the subset. -/
lemma cubeCoord_mono : Monotone (cubeCoord i (β := β)) := by
  intro S T h
  unfold cubeCoord
  split_ifs with hS hT
  exacts [le_rfl, absurd (h hS) hT, Fin.zero_le _, le_rfl]

/-- The two coordinates of a subset of `β` at a point `i`: its trace on `{b // b ≠ i}` and
whether it contains `i` (`1`) or not (`0`). -/
noncomputable def cubeSplit : Set β ⥤ Set {b // b ≠ i} × ULift.{u} (Fin 2) :=
  (Monotone.functor (f := fun S : Set β => Subtype.val ⁻¹' S)
      fun _ _ h => Set.preimage_mono h).prod'
    (Monotone.functor (f := fun S : Set β => ULift.up (cubeCoord i S))
      fun _ _ h => cubeCoord_mono i h)

/-- Reassembling a subset of `β` from its trace on `{b // b ≠ i}` and its `i`-coordinate. -/
def cubeJoin : Set {b // b ≠ i} × ULift.{u} (Fin 2) ⥤ Set β where
  obj x := Subtype.val '' x.1 ∪ {b | b = i ∧ x.2.down = 1}
  map {x y} φ := homOfLE (Set.union_subset_union (Set.image_mono (leOfHom φ.1))
    fun b hb => ⟨hb.1, le_antisymm (Fin.le_last _)
      (hb.2 ▸ (leOfHom φ.2 : x.2 ≤ y.2))⟩)

/-- Splitting a subset of `β` at `i` and reassembling it gives it back. -/
lemma cubeSplit_comp_cubeJoin : cubeSplit i ⋙ cubeJoin i = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun S => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  ext b
  change b ∈ Subtype.val '' (Subtype.val ⁻¹' S) ∪ {b | b = i ∧ cubeCoord i S = 1} ↔ b ∈ S
  by_cases hb : b = i
  · subst hb
    constructor
    · rintro (⟨c, hc, hcb⟩ | ⟨-, h⟩)
      · exact absurd hcb c.2
      · exact (cubeCoord_eq_one_iff b S).1 h
    · intro hS
      exact Or.inr ⟨rfl, (cubeCoord_eq_one_iff b S).2 hS⟩
  · constructor
    · rintro (⟨c, hc, rfl⟩ | ⟨h, -⟩)
      · exact hc
      · exact absurd h hb
    · intro hS
      exact Or.inl ⟨⟨b, hb⟩, hS, rfl⟩

/-- Reassembling a subset of `β` from its two coordinates and splitting it gives them back. -/
lemma cubeJoin_comp_cubeSplit : cubeJoin i ⋙ cubeSplit i = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => ?_)
    (fun _ _ _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  obtain ⟨T, ⟨c⟩⟩ := x
  refine Prod.ext ?_ (ULift.ext _ _ ?_)
  · ext b
    change b.1 ∈ Subtype.val '' T ∪ {b | b = i ∧ c = 1} ↔ b ∈ T
    constructor
    · rintro (⟨d, hd, hdb⟩ | ⟨h, -⟩)
      · rwa [← Subtype.ext hdb]
      · exact absurd h b.2
    · intro hb
      exact Or.inl ⟨b, hb, rfl⟩
  · change cubeCoord i (Subtype.val '' T ∪ {b | b = i ∧ c = 1}) = c
    have hi : cubeCoord i (Subtype.val '' T ∪ {b | b = i ∧ c = 1}) = 1 ↔ c = 1 := by
      rw [cubeCoord_eq_one_iff]
      constructor
      · rintro (⟨d, -, hd⟩ | ⟨-, h⟩)
        · exact absurd hd d.2
        · exact h
      · intro h
        exact Or.inr ⟨rfl, h⟩
    by_cases hc : c = 1
    · rw [hi.2 hc, hc]
    · have h0 : cubeCoord i (Subtype.val '' T ∪ {b | b = i ∧ c = 1}) ≠ 1 := fun h => hc (hi.1 h)
      omega

/-- The cube `nerve (Set β)` is the product of the cube `nerve (Set {b // b ≠ i})` and the
coordinate `Δ[1]` at `i`. -/
noncomputable def cubeSplitIso : nerve (Set β) ≅ nerve (Set {b // b ≠ i}) ⊗ Δ[1] :=
  nerveIsoOfInverse (cubeSplit i) (cubeJoin i) (cubeSplit_comp_cubeJoin i)
      (cubeJoin_comp_cubeSplit i) ≪≫ nerveProdIso _ _ ≪≫
    whiskerLeftIso _ (stdSimplex.isoNerve.{u} 1).symm

variable (β) in
/-- The boundary of the cube `nerve (Set β)`: the chains `S₀ ⊆ ⋯ ⊆ S_d` lying in a face, that
is, some `b` is missing from `S_d` or present in `S₀`. -/
def cubeBoundary : (nerve (Set β)).Subcomplex where
  obj d := {x | ∃ b, b ∉ x.obj (Fin.last _) ∨ b ∈ x.obj 0}
  map {d e} f x hx := by
    obtain ⟨b, hb⟩ := hx
    exact ⟨b, hb.imp (fun h h' => h (leOfHom (x.map (homOfLE (Fin.le_last _))) h'))
      (fun h => leOfHom (x.map (homOfLE (Fin.zero_le _))) h)⟩

/-- HTT's open box in the cube `nerve (Set β)` at `i`: the cube with its interior and the face
`{i ∉ S}` removed, as the preimage of Mathlib's open box `∂ × Δ[1] ∪ cube × Λ[1, 1]`
(HTT 1.1.5.10). -/
noncomputable def cubeOpenBox : (nerve (Set β)).Subcomplex :=
  ((cubeBoundary {b // b ≠ i}).unionProd Λ[1, 1]).preimage (cubeSplitIso i).hom

/-- A chain `S₀ ⊆ ⋯ ⊆ S_m` of subsets of `β` lies in HTT's open box at `i` exactly when it lies
in a face other than `{i ∉ S}`: `i ∈ S₀`, or some `b ≠ i` is missing from `S_m` or present in
`S₀` (HTT 1.1.5.10). -/
lemma mem_cubeOpenBox_iff {m : ℕ} (x : (nerve (Set β)) _⦋m⦌) :
    x ∈ (cubeOpenBox i).obj _ ↔
      i ∈ x.obj 0 ∨ ∃ b, b ≠ i ∧ (b ∉ x.obj (Fin.last m) ∨ b ∈ x.obj 0) := by
  refine (Subcomplex.mem_unionProd_iff (cubeBoundary _) Λ[1, 1]
    ((cubeSplitIso i).hom.app _ x)).trans ?_
  apply or_congr
  · rw [mem_horn_iff_notMem_range]
    change (∃ j : Fin 2, ∃ _ : j ≠ 1, j ∉ Set.range (fun k => cubeCoord i (x.obj k))) ↔ _
    constructor
    · rintro ⟨j, hj, hr⟩
      have hj0 : j = 0 := by omega
      subst hj0
      have h0 : cubeCoord i (x.obj 0) ≠ 0 := fun h => hr ⟨0, h⟩
      exact (cubeCoord_eq_one_iff i _).1 (by omega)
    · intro h
      refine ⟨0, by decide, ?_⟩
      rintro ⟨k, hk⟩
      have h1 : cubeCoord i (x.obj k) = 1 :=
        (cubeCoord_eq_one_iff i _).2 (leOfHom (x.map (homOfLE (Fin.zero_le k))) h)
      have hk' : cubeCoord i (x.obj k) = 0 := hk
      rw [h1] at hk'
      exact absurd hk' (by decide)
  · change (∃ b : {b // b ≠ i}, b.1 ∉ x.obj (Fin.last m) ∨ b.1 ∈ x.obj 0) ↔ _
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨b.1, b.2, hb⟩
    · rintro ⟨b, hb, h⟩
      exact ⟨⟨b, hb⟩, h⟩

/-- The inclusion of HTT's open box into the cube is an anodyne extension: the key step of HTT
1.1.5.10. -/
theorem anodyneExtensions_cubeOpenBox : anodyneExtensions (cubeOpenBox i).ι :=
  anodyneExtensions_preimage_ι _ _ (anodyneExtensions_openBox _ 1)

/-- Every map from HTT's open box into a Kan complex extends to the whole cube. -/
theorem exists_extension_cubeOpenBox {Z : SSet.{u}} [KanComplex Z]
    (f : (cubeOpenBox i : SSet.{u}) ⟶ Z) :
    ∃ g : nerve (Set β) ⟶ Z, (cubeOpenBox i).ι ≫ g = f :=
  exists_extension_of_anodyne (anodyneExtensions_cubeOpenBox i) f

end Canon.Models.CoherentNerve
