/-
The branches of a slide from the tree sphere of the nested shape.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideSegments
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreePaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeAppend

/-!
# The branches of a slide from one tree sphere

When erasing the first side of a triangle leaves a tree sphere of the nested shape, the 2-cell
across that side runs through the three branches and the two other sides of the triangle.

## Main results

* `EraseCompatible.triangle_branches`: the conditions of a slide.
* `TreeShape.appendIso_congr`: the isomorphism of blocks depends only on the colours at the
  leaves; `TreeShape.appendIso_transfer`: it is carried along maps of darts that keep them.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StringNet TreeShape

/-- Two splittings of a product of which the second factor is split. -/
theorem whiskerLeft_split_congr {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {w w' X X' Y Y' Z Z' : C} (κ : Z ≅ X ⊗ Y) (κ' : Z' ≅ X' ⊗ Y') (hw : w = w')
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (h₁ : w ⊗ Z = w' ⊗ Z')
    (h₂ : (w ⊗ X) ⊗ Y = (w' ⊗ X') ⊗ Y')
    (h : κ.hom ≫ eqToHom (congrArg₂ (· ⊗ ·) hX hY) = eqToHom hZ ≫ κ'.hom) :
    (w ◁ κ.hom ≫ (α_ w X Y).inv) ≫ eqToHom h₂ =
      eqToHom h₁ ≫ (w' ◁ κ'.hom ≫ (α_ w' X' Y').inv) := by
  subst hw hX hY hZ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  rw [h]

/-- The isomorphism that splits a block depends only on the colours at the leaves. -/
theorem TreeShape.appendIso_congr {ι : Type t} (s : ι → ι) {C : Type u} [Category.{v} C]
    [MonoidalCategory C] {z z' : ι → Center C} : ∀ (T T' : TreeShape) (i : ι)
    (_ : ∀ x ∈ (T.append T').leaves s i, z x = z' x)
    (e : (T.append T').block s z i = (T.append T').block s z' i)
    (e' : T.block s z i ⊗ T'.block s z (T.last s i) =
      T.block s z' i ⊗ T'.block s z' (T.last s i)),
    (appendIso s z T T' i).hom ≫ eqToHom e' = eqToHom e ≫ (appendIso s z' T T' i).hom
  | nil, T', i, _, e, e' => by
    have key : ∀ {X X' : Center C} (h₁ : X = X') (h₂ : 𝟙_ (Center C) ⊗ X = 𝟙_ _ ⊗ X'),
        (λ_ X).inv ≫ eqToHom h₂ = eqToHom h₁ ≫ (λ_ X').inv := by
      rintro X _ rfl h₂
      simp
    exact key e e'
  | leaf r, T', i, h, e, e' => by
    have h' := fun x hx => h x (List.mem_cons_of_mem i hx)
    have hl := leaves_append (s := s) r T' (s i)
    have hw : z i = z' i := h i List.mem_cons_self
    have hr : r.block s z (s i) = r.block s z' (s i) :=
      block_congr s r _ fun x hx => h' x (hl ▸ List.mem_append_left _ hx)
    have hT : T'.block s z (r.last s (s i)) = T'.block s z' (r.last s (s i)) :=
      block_congr s T' _ fun x hx => h' x (hl ▸ List.mem_append_right _ hx)
    have ih := appendIso_congr s r T' (s i) h' (block_congr s _ _ h')
      (congrArg₂ (· ⊗ ·) hr hT)
    exact whiskerLeft_split_congr _ _ hw hr hT (block_congr s _ _ h') e e' ih
  | spike a r, T', i, h, e, e' => by
    have ha' := fun x hx => h x (List.mem_append_left _ hx)
    have h' := fun x hx => h x (List.mem_append_right _ hx)
    have hl := leaves_append (s := s) r T' (s (a.last s (s i)))
    have hw : a.block s z (s i) = a.block s z' (s i) := block_congr s a _ ha'
    have hr : r.block s z (s (a.last s (s i))) = r.block s z' (s (a.last s (s i))) :=
      block_congr s r _ fun x hx => h' x (hl ▸ List.mem_append_left _ hx)
    have hT : T'.block s z (r.last s (s (a.last s (s i)))) =
        T'.block s z' (r.last s (s (a.last s (s i)))) :=
      block_congr s T' _ fun x hx => h' x (hl ▸ List.mem_append_right _ hx)
    have ih := appendIso_congr s r T' (s (a.last s (s i))) h' (block_congr s _ _ h')
      (congrArg₂ (· ⊗ ·) hr hT)
    exact whiskerLeft_split_congr _ _ hw hr hT (block_congr s _ _ h') e e' ih

/-- The splitting of a block along a map of darts that keeps the colours at the leaves. -/
theorem TreeShape.appendIso_transfer {ι ι' : Type t} {s : ι → ι} {s' : ι' → ι'} {C : Type u}
    [Category.{v} C] [MonoidalCategory C] (j : ι → ι') {z : ι → Center C} {z' : ι' → Center C}
    (T T' : TreeShape) {i : ι} {i' : ι'}
    (hj : ∀ m < (T.append T').len 0, j (s^[m] i) = s'^[m] i')
    (hz : ∀ x ∈ (T.append T').leaves s i, z x = z' (j x)) :
    ∃ (e : (T.append T').block s z i = (T.append T').block s' z' i')
      (eT : T.block s z i = T.block s' z' i')
      (eT' : T'.block s z (T.last s i) = T'.block s' z' (T.last s' i')),
      (appendIso s z T T' i).hom ≫ eqToHom (congrArg₂ (· ⊗ ·) eT eT') =
        eqToHom e ≫ (appendIso s' z' T T' i').hom := by
  have hlen := len_append T T' 0
  have hl := leaves_append (s := s) T T' i
  have hT : ∀ m < T.len (T'.len 0), j (s^[m] i) = s'^[m] i' := hlen ▸ hj
  have hT' : ∀ m < T'.len 0, j (s^[m] (T.last s i)) = s'^[m] (T.last s' i') := fun m hm => by
    have h := hT (T.len m) (by rw [T.len_eq_add m, T.len_eq_add (T'.len 0)]; omega)
    rwa [T.iterate_len s, T.iterate_len s'] at h
  have e₁ := block_congr s (T.append T') i (z' := z' ∘ j) hz
  have e₂ := block_map s s' j z' (T.append T') 0 hj
  have t₁ := block_congr s T i (z' := z' ∘ j) fun x hx => hz x (hl ▸ List.mem_append_left _ hx)
  have t₁' := block_congr s T' (T.last s i) (z' := z' ∘ j)
    fun x hx => hz x (hl ▸ List.mem_append_right _ hx)
  have t₂ := block_map s s' j z' T (T'.len 0) hT
  have t₂' := block_map s s' j z' T' 0 hT'
  refine ⟨e₁.trans e₂, t₁.trans t₂, t₁'.trans t₂', ?_⟩
  rw [← eqToHom_trans (congrArg₂ (· ⊗ ·) t₁ t₁') (congrArg₂ (· ⊗ ·) t₂ t₂'), ← eqToHom_trans e₁ e₂,
    ← Category.assoc, appendIso_congr s T T' i hz e₁, Category.assoc, Category.assoc]
  exact congrArg (eqToHom e₁ ≫ ·) (appendIso_map s s' j z' T T' 0 hj e₂ _)

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {o : Orientation M} {o' : Orientation M'}
  {base : F → D} {base' : F' → D'} {a r c : TreeShape} {L P Q : D}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] {Y' : F' → Option (Center C)}

/-- **The conditions of a slide from the tree sphere of the nested shape.** -/
theorem EraseCompatible.triangle_branches
    (hc : EraseCompatible M M' ι (M.flip L) o o' base base') {f₁ : F'}
    (hf : hc.1.faceMap (M.face (M.flip L)) = f₁)
    (hΔ : StringNet.walk M (M.flip L) = [M.flip L, P, Q])
    (h : IsTreeSphere M' base' Y' f₁ (spike (spike a r) c)) :
    Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = a.len (r.len (c.len 0 + 1) + 1) + 1 ∧
      a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q ∧
      r.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) = M.flip P := by
  set s := ⇑(M.rot⁻¹ * M.flip) with hs
  set s' := ⇑(M'.rot⁻¹ * M'.flip) with hs'
  set i := base' f₁
  have hw := hc.map_walk_new f₁ (hf ▸ hc.new_faceMap)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (walk_period_pos (M := M) L).ne'
  have hL : (StringNet.walk M (M.flip (M.flip L))).tail = List.iterate s (s L) n := by
    rw [M.flip_flip, StringNet.walk, hn]
    rfl
  rw [hL, hΔ] at hw
  have hper := h.period
  simp only [len] at hper
  have hlen := congrArg List.length hw
  simp only [StringNet.walk, List.length_map, List.length_iterate, List.length_append,
    List.tail_cons, List.length_cons, List.length_nil] at hlen
  have hn' : n = a.len (r.len (c.len 0 + 1) + 1) := by omega
  have hget : ∀ m < 2 + n, ([P, Q] ++ List.iterate s (s L) n)[m]? = some (ι (s'^[m] i)) :=
    fun m hm => by
      have h' := List.getElem_of_eq hw (i := m)
        (by rw [List.length_map, StringNet.walk, List.length_iterate]; omega)
      simp only [StringNet.walk, List.getElem_map, List.getElem_iterate, List.tail_cons] at h'
      rw [h', List.getElem?_eq_getElem]
  have h₀ : ι i = P := by simpa using (hget 0 (by omega)).symm
  have h₁ : ι (s' i) = Q := by simpa using (hget 1 (by omega)).symm
  have hseg : ∀ m < n, ι (s'^[m] (s' (s' i))) = s^[m] (s L) := fun m hm => by
    have h' := hget (m + 2) (by omega)
    rw [List.getElem?_append_right (by simp), Function.iterate_add_apply] at h'
    simpa [hm] using h'.symm
  obtain ⟨⟨-, -, hla⟩, -, hlr⟩ : ((spike a r).Paired s' M'.flip (s' i)) ∧
      c.Paired s' M'.flip (s' ((spike a r).last s' (s' i))) ∧
        (spike a r).last s' (s' i) = M'.flip i := h.paired
  have hrs : r.last s (s (M.flip Q)) = ι (r.last s' (s' (a.last s' (s' (s' i))))) ∧
      a.last s (s L) = M.flip Q := by
    have e₁ := hseg (a.len 0) (by rw [hn', a.len_eq_add (r.len _ + 1)]; omega)
    have e₂ := hseg (r.len 0 + (a.len 0 + 1)) (by
      rw [hn', a.len_eq_add (r.len _ + 1), r.len_eq_add (c.len 0 + 1)]; omega)
    have ha : s^[a.len 0] (s L) = a.last s (s L) := a.iterate_len s 0 _
    have hq : a.last s (s L) = M.flip Q := by
      rw [← ha, ← e₁, show s'^[a.len 0] (s' (s' i)) = a.last s' (s' (s' i)) from
        a.iterate_len s' 0 _, hla, hc.1.flip_apply, h₁]
    refine ⟨?_, hq⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply',
      show s'^[a.len 0] (s' (s' i)) = a.last s' (s' (s' i)) from a.iterate_len s' 0 _,
      show s'^[r.len 0] (s' (a.last s' (s' (s' i)))) = r.last s' (s' (a.last s' (s' (s' i)))) from
        r.iterate_len s' 0 _, Function.iterate_add_apply, Function.iterate_succ_apply', ha, hq,
      show s^[r.len 0] (s (M.flip Q)) = r.last s (s (M.flip Q)) from r.iterate_len s 0 _] at e₂
    exact e₂.symm
  refine ⟨hn.trans (congrArg (· + 1) hn'), hrs.2, hrs.1.trans ?_⟩
  exact (congrArg ι hlr).trans ((hc.1.flip_apply i).trans (congrArg M.flip h₀))

end ShortProofs.TuraevViroExtended
