import Canon.Lemmas.FurtherTheory.AGS.NaturalValues

/-!
# Natural endomorphisms for pairs of indices

In a semisimple category let `w i j` be endomorphisms of every object, for indices `i`, `j`, that
are natural and satisfy `w i j ≫ w j l = w i l` as soon as the indices are large, where large
depends on the objects. Then automorphisms of the identity functor, one for each index, have these
endomorphisms as their quotients: on a simple object they are scalars, and one fixed large index
for each simple object gives the automorphisms.

## Main results

* `SatakeTheory.exists_naturalQuotient`
-/

universe w v u t

open CategoryTheory TensorCat

namespace SatakeTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Endomorphisms for pairs of indices are quotients.** If `w i j` is natural and `w i j ≫ w j l`
is `w i l` for all large indices, then `w i j` is the quotient of two automorphisms of the identity
functor. -/
theorem exists_naturalQuotient (k : Type w) [Field k] [IsAlgClosed k] [Linear k C]
    [IsLocallyFinite k C] [IsSemisimple C] {I : Type t} {E : ℕ → Set I} (hE : Antitone E)
    (hne : ∀ n, (E n).Nonempty) (w : I → I → ∀ X : C, X ⟶ X)
    (hcomp : ∀ X, ∃ n, ∀ i ∈ E n, w i i X = 𝟙 X ∧ ∀ j ∈ E n, ∀ l ∈ E n,
      w i j X ≫ w j l X = w i l X)
    (hnat : ∀ X Y : C, ∃ n, ∀ (f : X ⟶ Y), ∀ i ∈ E n, ∀ j ∈ E n, f ≫ w i j Y = w i j X ≫ f) :
    ∃ y : I → ∀ X : C, X ≅ X, (∀ i {X Y : C} (f : X ⟶ Y), f ≫ (y i Y).hom = (y i X).hom ≫ f) ∧
      ∀ X, ∃ n, ∀ i ∈ E n, ∀ j ∈ E n, (y j X).hom = (y i X).hom ≫ w i j X := by
  classical
  have hfin := IsLocallyFinite.finite_hom (k := k) (C := C)
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  choose N hN using hcomp
  choose i₀ hi₀ using fun a : SimpleClass C => hne (N a.out)
  have hmem : ∀ {m n : ℕ} {i : I}, i ∈ E n → m ≤ n → i ∈ E m := fun hi h => hE h hi
  have hr : ∀ (a : SimpleClass C) (j : I), ∃ r : k, r ≠ 0 ∧
      (j ∈ E (N a.out) → w (i₀ a) j a.out = r • 𝟙 a.out) := by
    intro a j
    by_cases hj : j ∈ E (N a.out)
    · obtain ⟨r, hr⟩ := (endomorphism_simple_eq_smul_id k (w (i₀ a) j a.out))
      refine ⟨r, ?_, fun _ => hr.symm⟩
      rintro rfl
      have h := (hN a.out _ (hi₀ a)).2 _ hj _ (hi₀ a)
      rw [← hr, (hN a.out _ (hi₀ a)).1, zero_smul, Limits.zero_comp] at h
      exact id_nonzero a.out h.symm
    · exact ⟨1, one_ne_zero, fun h => absurd h hj⟩
  choose r hr₀ hr using hr
  choose y hy using fun j : I => FurtherTheory.exists_natIso_values k (fun a => r a j)
    (fun a => hr₀ a j)
  refine ⟨fun i => (y i).app, fun i _ _ f => (y i).hom.naturality f, fun X => ?_⟩
  obtain ⟨D⟩ := nonempty_decomposition_out k X
  choose n₃ h₃ using fun j => hnat (D.idx j |>.out) X
  refine ⟨Finset.univ.sup fun j => max (N (D.idx j).out) (n₃ j), fun i hi j hj => ?_⟩
  rw [← D.total_comp ((y j).app X).hom, ← D.total_comp (((y i).app X).hom ≫ w i j X)]
  refine Finset.sum_congr rfl fun l _ => congrArg (D.π l ≫ ·) ?_
  have hl : max (N (D.idx l).out) (n₃ l) ≤ Finset.univ.sup fun j => max (N (D.idx j).out) (n₃ j) :=
    Finset.le_sup (f := fun j => max (N (D.idx j).out) (n₃ j)) (Finset.mem_univ l)
  have hi' := hmem hi hl
  have hj' := hmem hj hl
  have e : ∀ i, D.ι l ≫ ((y i).app X).hom = r (D.idx l) i • D.ι l := fun i =>
    ((y i).hom.naturality (D.ι l)).trans (by simp [hy])
  rw [e, reassoc_of% e, Linear.smul_comp, h₃ l _ i (hmem hi' (le_max_right _ _)) j
    (hmem hj' (le_max_right _ _))]
  have h := (hN _ _ (hi₀ _)).2 i (hmem hi' (le_max_left _ _)) j (hmem hj' (le_max_left _ _))
  rw [hr _ i (hmem hi' (le_max_left _ _)), hr _ j (hmem hj' (le_max_left _ _)), Linear.smul_comp,
    Category.id_comp] at h
  rw [← Linear.smul_comp, h, Linear.smul_comp, Category.id_comp]

end SatakeTheory
