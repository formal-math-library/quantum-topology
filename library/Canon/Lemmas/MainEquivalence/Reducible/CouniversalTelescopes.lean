import Canon.Lemmas.MainEquivalence.Reducible.CouniversalImages

/-!
# Telescopes of couniversal arrows

Let `G` be an exact functor with a right adjoint that keeps telescopes, and let `W n ⟶ T` be a
telescope.  Objects with couniversal arrows from their images under `G` to the `W n`, and to `T`,
are a telescope, too, and its maps are those that the couniversal arrows give.

## Main results

* `MainEquivalence.exists_telescope_of_bijective`
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick

namespace MainEquivalence

/-- Couniversal arrows have isomorphic sources. -/
theorem exists_iso_of_bijective {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {z : D}
    {y y' : C} {β : F.obj y ⟶ z} {β' : F.obj y' ⟶ z}
    (hβ : ∀ N, Function.Bijective fun φ : N ⟶ y => F.map φ ≫ β)
    (hβ' : ∀ N, Function.Bijective fun φ : N ⟶ y' => F.map φ ≫ β') :
    ∃ i : y ≅ y', F.map i.hom ≫ β' = β := by
  obtain ⟨f, hf⟩ := (hβ' y).2 β
  obtain ⟨g, hg⟩ := (hβ y').2 β'
  dsimp only at hf hg
  exact ⟨⟨f, g, (hβ y).1 (by simp [hg, hf]), (hβ' y').1 (by simp [hg, hf])⟩, hf⟩

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Preadditive C]
  [HasCoproducts.{u} C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Preadditive D] [HasCoproducts.{u} D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Telescopes of couniversal arrows.** -/
theorem exists_telescope_of_bijective {G : C ⥤ D} {R : D ⥤ C} (aR : G ⊣ R) [R.CommShift ℤ]
    [R.IsTriangulated] [PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) R] {P : D ⥤ E} {Q : C ⥤ E}
    (κ : Q ≅ G ⋙ P)
    -- the telescope
    {W : ℕ → D} {s : ∀ n, W n ⟶ W (n + 1)} {T : D} {a : _ ⟶ T} {b : T ⟶ _}
    (hT : Triangle.mk (telescopeMap.{u} W s) a b ∈ distTriang D) {z : E} {β : P.obj T ⟶ z}
    (hβ : ∀ N, Function.Bijective fun φ : N ⟶ T => P.map φ ≫ β)
    -- the terms
    {V : ℕ → C} {t : ∀ n, V n ⟶ V (n + 1)} {α : ∀ n, G.obj (V n) ⟶ W n}
    (hα : ∀ n N, Function.Bijective fun φ : N ⟶ V n => G.map φ ≫ α n)
    (ht : ∀ n, G.map (t n) ≫ α (n + 1) = α n ≫ s n) {S : C} {γ : Q.obj S ⟶ z}
    (hγ : ∀ N, Function.Bijective fun φ : N ⟶ S => Q.map φ ≫ γ) {c : ∀ n, V n ⟶ S}
    (hc : ∀ n, Q.map (c n) ≫ γ = κ.hom.app (V n) ≫ P.map (α n ≫
      Sigma.ι (fun n : ULift.{u} ℕ => W n.down) ⟨n⟩ ≫ a) ≫ β) :
    ∃ b, Triangle.mk (telescopeMap.{u} V t) (Sigma.desc fun n => c n.down) b ∈ distTriang C := by
  have hR (A N) : Function.Bijective fun φ : N ⟶ R.obj A => G.map φ ≫ aR.counit.app A :=
    (aR.homEquiv N A).symm.bijective
  choose e he using fun n => exists_iso_of_bijective (hα n) (hR (W n))
  have hβ' (N) : Function.Bijective fun φ : N ⟶ R.obj T =>
      Q.map φ ≫ κ.hom.app _ ≫ P.map (aR.counit.app T) ≫ β := by
    refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
      ((κ.app N).symm.homFromEquiv.bijective.comp ((hβ _).comp (hR T N)))
    simp [Iso.homFromEquiv]
  obtain ⟨i, hi⟩ := exists_iso_of_bijective hβ' hγ
  obtain ⟨b', h⟩ := exists_telescope_functor hT R i
  obtain ⟨b'', h'⟩ := exists_telescope_of_iso (t := t) h e
    (fun n => (hR _ _).1 (by simp [he, ht, reassoc_of% he])) (Iso.refl _)
  refine ⟨b'', ?_⟩
  convert h' using 4 with n
  refine (hγ _).1 ?_
  have h₁ := congr(P.map $(aR.counit_naturality (Sigma.ι (fun n : ULift.{u} ℕ => W n.down) n ≫ a)))
  rw [P.map_comp, P.map_comp] at h₁
  simp only [Iso.refl_hom, Category.comp_id, Sigma.ι_desc, Q.map_comp, Category.assoc, hi, hc, ← he,
    P.map_comp, Functor.comp_map, κ.hom.naturality_assoc, reassoc_of% h₁]

end MainEquivalence
