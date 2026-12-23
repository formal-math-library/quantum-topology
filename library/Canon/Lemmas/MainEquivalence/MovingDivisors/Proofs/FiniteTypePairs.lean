import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OuterFields

/-!
# Points of fibre products over algebras of finite type

Let `X` and `Y` be prestacks in groupoids over `Z` whose points come from points over algebras of
finite type. If two maps from such points of `Z` to one point factor through a third one, the points
of the fibre product come from points over algebras of finite type, too.

## Main result

* `MainEquivalence.exists_finiteType_fiberProduct`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X Y Z : ClassicalPrestack k}
  {F : X.toBasedCategory ⥤ᵇ Z.toBasedCategory} {G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}

/-- A map out of the image of a point is the image of a map, up to a vertical isomorphism. -/
theorem exists_lift_of_map {a : X.obj} {c : Z.obj} (h : F.obj a ⟶ c) :
    ∃ (b : X.obj) (m : a ⟶ b) (e : F.obj b ≅ c), X.p.obj b = Z.p.obj c ∧ F.map m ≫ e.hom = h := by
  obtain ⟨b, m, hm⟩ := X.exists_lift a (eqToHom (F.w_obj a).symm ≫ Z.p.map h)
  rw [IsHomLift.lift_eqToHom_comp_iff] at hm
  have := (F.isHomLift_iff (Z.p.map h) m).2 hm
  have := Z.isStronglyCocartesian_of_isHomLift (Z.p.map h) (F.map m)
  have := Z.isStronglyCocartesian_of_isHomLift (Z.p.map h) h
  exact ⟨b, m, Functor.IsCocartesian.codomainUniqueUpToIso Z.p (Z.p.map h) (F.map m) h,
    IsHomLift.codomain_eq X.p (Z.p.map h) m, Functor.IsCocartesian.fac Z.p (Z.p.map h) (F.map m) h⟩

/-- **Points of a fibre product come from algebras of finite type.** -/
theorem exists_finiteType_fiberProduct
    (hX : ∀ x : X.obj, ∃ x₀ : X.obj, Algebra.FiniteType k (X.p.obj x₀) ∧ Nonempty (x₀ ⟶ x))
    (hY : ∀ y : Y.obj, ∃ y₀ : Y.obj, Algebra.FiniteType k (Y.p.obj y₀) ∧ Nonempty (y₀ ⟶ y))
    (hZ : ∀ {a b z : Z.obj} (f : a ⟶ z) (g : b ⟶ z), Algebra.FiniteType k (Z.p.obj a) →
      Algebra.FiniteType k (Z.p.obj b) → ∃ (c : Z.obj) (f' : a ⟶ c) (g' : b ⟶ c) (h : c ⟶ z),
        Algebra.FiniteType k (Z.p.obj c) ∧ f' ≫ h = f ∧ g' ≫ h = g)
    (P : (fiberProduct F G).obj) : ∃ Q : (fiberProduct F G).obj,
      Algebra.FiniteType k ((fiberProduct F G).p.obj Q) ∧ Nonempty (Q ⟶ P) := by
  let P' : FiberProductPoint F G := P
  obtain ⟨x₀, hx₀, ⟨m⟩⟩ := hX P'.fst
  obtain ⟨y₀, hy₀, ⟨n⟩⟩ := hY P'.snd
  obtain ⟨c, f, g, h, hc, hf, hg⟩ := hZ (F.map m ≫ P'.iso.hom) (G.map n)
    (by rw [F.w_obj]; exact hx₀) (by rw [G.w_obj]; exact hy₀)
  obtain ⟨x, i, e, hx, hi⟩ := exists_lift_of_map f
  obtain ⟨χ, hχ, -⟩ := exists_map_eq_of_comp (G := F) i m (θ := e.hom ≫ h ≫ P'.iso.inv)
    (by rw [reassoc_of% hi, reassoc_of% hf, Iso.hom_inv_id, Category.comp_id])
  obtain ⟨Q, -, q, hQ, -⟩ := exists_fiberProduct_hom P χ n (g ≫ e.inv) (by
    rw [hχ, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    simp [P', hg])
  refine ⟨Q, ?_, ⟨q⟩⟩
  change Algebra.FiniteType k (X.p.obj Q.fst)
  rwa [hQ, hx]

end MainEquivalence
