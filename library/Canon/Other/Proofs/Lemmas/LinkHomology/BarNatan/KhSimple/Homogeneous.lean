import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Discs
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Undotted

/-!
# Homogeneous morphisms of `Cob³/l`

The morphisms of a given degree form submodules, which stacking adds up. Those of the degree of
a cobordism made of discs are its multiples; so the endomorphisms of degree zero of a pairing are
the multiples of its identity.
-/

namespace Canon.BarNatan

open CategoryTheory

variable {n : ℕ} {k : Type*} [CommRing k]

/-- The degree adds up under stacking. -/
theorem Cobordism.degree_comp {S T U : Smoothing n} (f : Cobordism S T) (g : Cobordism T U) :
    (f.comp g).degree = f.degree + g.degree := by
  have hd : ∀ X : Multiset (ComponentData (S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n)))),
      ((amalgamate X).map ComponentData.degree).sum = (X.map ComponentData.degree).sum ∧
      ((amalgamate X).map ComponentData.dots).sum = (X.map ComponentData.dots).sum := fun X => by
    rw [← degree_sum, ← degree_sum, ← dots_sum, ← dots_sum, sum_amalgamate]
    exact ⟨rfl, rfl⟩
  simp only [degree, comp_components, compComponents, Multiset.map_map, Function.comp_def,
    ComponentData.comap_degree, ComponentData.comap_dots, (hd _).1, (hd _).2, Multiset.map_add,
    ComponentData.map_degree, ComponentData.map_dots, Multiset.sum_add, Nat.cast_add]
  ring

/-- Without dots the degree is the sum of the degrees of the components. -/
theorem Cobordism.IsUndotted.degree_eq {S T : Smoothing n} {f : Cobordism S T}
    (hf : f.IsUndotted) : f.degree = (f.components.map ComponentData.degree).sum := by
  rw [Cobordism.degree, Multiset.sum_eq_zero (s := f.components.map ComponentData.dots)
      (by simpa [IsUndotted] using hf)]
  simp

namespace UndottedCob

variable (k) in
/-- The morphisms of degree `d`: combinations of cobordisms without dots of that degree. -/
noncomputable def homDegree (d : ℤ) (X Y : UndottedCob k n) : Submodule k (X ⟶ Y) :=
  Submodule.span k
    {x | ∃ (f : Cobordism X.smoothing Y.smoothing) (hf : f.IsUndotted),
      f.degree = d ∧ ofCobordism f hf = x}

/-- A cobordism without dots is homogeneous of its degree. -/
theorem ofCobordism_mem_homDegree {X Y : UndottedCob k n}
    (f : Cobordism X.smoothing Y.smoothing) (hf : f.IsUndotted) :
    ofCobordism f hf ∈ homDegree k f.degree X Y :=
  Submodule.subset_span ⟨f, hf, rfl, rfl⟩

/-- The identity has degree zero. -/
theorem id_mem_homDegree (X : UndottedCob k n) : 𝟙 X ∈ homDegree k 0 X X :=
  Submodule.subset_span ⟨Cobordism.id X.smoothing, Cobordism.isUndotted_id _, by
    rw [(Cobordism.isUndotted_id _).degree_eq]
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
    rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨_, -, rfl⟩ := Multiset.mem_map.1 hp <;>
      rfl, rfl⟩

/-- Degrees add up under composition. -/
theorem comp_mem_homDegree {X Y Z : UndottedCob k n} {d e : ℤ} {x : X ⟶ Y} {y : Y ⟶ Z}
    (hx : x ∈ homDegree k d X Y) (hy : y ∈ homDegree k e Y Z) :
    x ≫ y ∈ homDegree k (d + e) X Z := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [Preadditive.add_comp]; exact add_mem ha hb)
    (fun c a _ ha => by rw [Linear.smul_comp]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨f, hf, rfl, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [Preadditive.comp_add]; exact add_mem ha hb)
    (fun c a _ ha => by rw [Linear.comp_smul]; exact Submodule.smul_mem _ c ha) hy
  rintro _ ⟨g, hg, rfl, rfl⟩
  rw [ofCobordism_comp]
  exact Submodule.subset_span ⟨_, hf.comp hg, f.degree_comp g, rfl⟩

/-- A morphism of the degree of discs is a multiple of them. -/
theorem exists_smul_of_mem_homDegree {X Y : UndottedCob k n}
    {f : Cobordism X.smoothing Y.smoothing} (hf : f.IsDiscs) {x : X ⟶ Y}
    (hx : x ∈ homDegree k f.degree X Y) : ∃ c : k, x = c • ofCobordism f hf.isUndotted := by
  refine Submodule.span_induction ?_ ⟨0, by simp⟩
    (fun a b _ _ ⟨c, hc⟩ ⟨c', hc'⟩ => ⟨c + c', by rw [hc, hc', add_smul]⟩)
    (fun r a _ ⟨c, hc⟩ => ⟨r * c, by rw [hc, smul_smul]⟩) hx
  rintro _ ⟨g, hg, hdeg, rfl⟩
  rw [hg.degree_eq, hf.isUndotted.degree_eq] at hdeg
  obtain ⟨c, hc⟩ := hf.exists_localClass_eq_smul (k := k) hg hdeg
  exact ⟨c, Subtype.ext hc⟩

end UndottedCob

end Canon.BarNatan
