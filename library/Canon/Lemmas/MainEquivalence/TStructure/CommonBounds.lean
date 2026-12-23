import Canon.Lemmas.MainEquivalence.TStructure.ReadDegrees
import Canon.Lemmas.MainEquivalence.TStructure.RightAdjoint

/-!
# One lower bound for families of functors

Let every object of a class embed in one on which all functors of a family vanish below degree `b`,
with a cokernel in the class.  If each functor of the family has some lower bound on the class, then
`b` is a lower bound for all of them.  Such embeddings are the units of adjunctions whose left
adjoint detects degrees.

If the functors are seen by maps to objects of bounded degrees, this gives one lower bound for their
values at the objects `r M`, `r` the right adjoint of a functor `c` with a fully faithful left
adjoint.

## Main results

* `SatakeTheory.MainEquivalence.isZero_shift_of_embeddings`: the common bound.
* `SatakeTheory.MainEquivalence.exists_distTriang_unit`: the unit of an adjunction.
* `SatakeTheory.MainEquivalence.nonempty_iso_of_bijective_map`: where two adjoints agree.
* `SatakeTheory.MainEquivalence.isZero_shift_rightAdjoint`: values at the objects `r M`.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace SatakeTheory.MainEquivalence

/-- Let `e ⊣ c ⊣ r` with `e` fully faithful.  If `c` is bijective on maps to `e B`, then `r B` is
`e B`. -/
theorem nonempty_iso_of_bijective_map {C D : Type*} [Category* C] [Category* D] {e r : D ⥤ C}
    {c : C ⥤ D} (adj : e ⊣ c) (adj' : c ⊣ r) [IsIso adj.unit] {B : D}
    (h : ∀ G, Function.Bijective (c.map : (G ⟶ e.obj B) → _)) : Nonempty (r.obj B ≅ e.obj B) := by
  have : IsIso (adj'.unit.app (e.obj B)) := isIso_of_yoneda_map_bijective _ fun G => by
    have h' : (fun g : G ⟶ e.obj B => g ≫ adj'.unit.app (e.obj B)) =
        adj'.homEquiv G (c.obj (e.obj B)) ∘ c.map := funext fun g => by
      rw [Function.comp_apply, adj'.homEquiv_unit]
      exact adj'.unit.naturality g
    exact h' ▸ (Equiv.bijective _).comp (h G)
  exact ⟨r.mapIso (asIso (adj.unit.app B)) ≪≫ (asIso (adj'.unit.app (e.obj B))).symm⟩

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- **A common lower bound**: if every object of a class embeds in one on which the functors `H i`
vanish below degree `b`, with cokernel in the class, then they vanish there on the whole class, as
soon as each of them alone has a lower bound on it. -/
theorem isZero_shift_of_embeddings {ι : Type*} {A : ι → Type*} [∀ i, Category* (A i)]
    [∀ i, Abelian (A i)] (H : ∀ i, C ⥤ A i) [∀ i, (H i).IsHomological] {P : ObjectProperty C}
    {b : ℤ} (hb : ∀ i, ∃ a : ℤ, ∀ X, P X → ∀ m < a, IsZero ((H i).obj (X⟦m⟧)))
    (h : ∀ X, P X → ∃ (Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g δ ∈ distTriang C ∧ P Z ∧ ∀ i, ∀ m < b, IsZero ((H i).obj (Y⟦m⟧)))
    (i : ι) {X : C} (hX : P X) {m : ℤ} (hm : m < b) : IsZero ((H i).obj (X⟦m⟧)) := by
  obtain ⟨a, ha⟩ := hb i
  suffices key : ∀ (n : ℕ) (X : C), P X → ∀ m < b, m < a + n → IsZero ((H i).obj (X⟦m⟧)) from
    key (m - a + 1).toNat X hX m hm (by lia)
  intro n
  induction n with
  | zero => exact fun X hX m _ h => ha X hX m (by simpa using h)
  | succ n ih =>
    intro X hX m hm hn
    obtain ⟨Y, Z, f, g, δ, hT, hZ, hY⟩ := h X hX
    let _ := Functor.ShiftSequence.tautological (H i) ℤ
    have : Mono (((H i).shift m).map f) :=
      ((H i).homologySequence_mono_shift_map_mor₁_iff _ hT (m - 1) m (by lia)).2
        ((ih Z hZ (m - 1) (by lia) (by push_cast at hn; lia)).eq_of_src _ _)
    exact show IsZero (((H i).shift m).obj X) from
      IsZero.of_mono (((H i).shift m).map f) (show IsZero (((H i).shift m).obj Y) from hY i m hm)

/-- **The unit of an adjunction** whose left adjoint detects the objects of degrees at least zero is
an embedding with cokernel of such degrees. -/
theorem exists_distTriang_unit {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] {G : D ⥤ C}
    (adj : F ⊣ G) {t : TStructure C} {T : TStructure D} (hF : ∀ X, T.ge 0 (F.obj X) ↔ t.ge 0 X)
    (hG : ∀ Y, T.ge 0 Y → t.ge 0 (G.obj Y)) {X : C} (hX : t.ge 0 X) :
    ∃ (Z : C) (g : G.obj (F.obj X) ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk (adj.unit.app X) g δ ∈ distTriang C ∧ t.ge 0 Z := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle (adj.unit.app X)
  refine ⟨Z, g, δ, hT, (hF Z).1 ((T.ge_iff_isGE _ _).2
    ((T.isGE_iff_orthogonal (-1) 0 (by lia) _).2 fun W f hW => ?_))⟩
  have hT' := F.map_distinguished _ hT
  have : IsSplitMono (F.map (adj.unit.app X)) := ⟨⟨⟨_, adj.left_triangle_components X⟩⟩⟩
  have h₀ := Triangle.mor₃_eq_zero_of_mono₁ _ hT' (show Mono (F.map (adj.unit.app X)) from
    inferInstance)
  obtain ⟨f', rfl⟩ := Triangle.coyoneda_exact₃ _ hT' f ((congrArg (f ≫ ·) h₀).trans comp_zero)
  have : T.IsGE (F.obj (G.obj (F.obj X))) 0 := ⟨(hF _).2 (hG _ ((hF X).2 hX))⟩
  have h : f' = 0 := T.zero (Y := F.obj (G.obj (F.obj X))) f' (-1) 0 (by lia)
  exact (congrArg (· ≫ F.map g) h).trans zero_comp

/-- **One lower bound for the values at the objects `r M`**.  Let `e ⊣ c ⊣ r`, let `c` raise degrees
by a bounded number, and let maps to objects of degrees at most `a` see the cohomology of the
functors `H i`.  Let every `M` of a class of objects of degrees at least zero embed in some `B` with
`r B ≅ e B` that has no maps to objects of degrees less than `-d`, with cokernel in the class. -/
theorem isZero_shift_rightAdjoint {e r : D ⥤ C} {c : C ⥤ D} [c.CommShift ℤ]
    [r.CommShift ℤ] [r.IsTriangulated] [e.CommShift ℤ] (adj : e ⊣ c) (adj' : c ⊣ r)
    {t : TStructure C} {T : TStructure D} {n : ℤ} (hc : ∀ m X, t.le m X → T.le (m + n) (c.obj X))
    {ι : Type*} {A : ι → Type*} [∀ i, Category* (A i)] [∀ i, Abelian (A i)] (H : ∀ i, C ⥤ A i)
    [∀ i, (H i).IsHomological]
    (hH : ∀ i, ∃ a : ℤ, ∀ X, t.ge (-n) X → ∀ m < a, IsZero ((H i).obj (X⟦m⟧))) {a : ℤ}
    (hU : ∀ i (X : C) (m : ℤ), ¬ IsZero ((H i).obj (X⟦m⟧)) →
      ∃ G, t.le a G ∧ ∃ f : X⟦m⟧ ⟶ G, f ≠ 0)
    {P : ObjectProperty D} (hP : ∀ M, P M → T.ge 0 M) {d : ℤ}
    (h : ∀ M, P M → ∃ (B M' : D) (f : M ⟶ B) (g : B ⟶ M') (δ : M' ⟶ M⟦(1 : ℤ)⟧),
      Triangle.mk f g δ ∈ distTriang D ∧ P M' ∧ Nonempty (r.obj B ≅ e.obj B) ∧
        ∀ Q m, T.le m Q → m < -d → ∀ φ : B ⟶ Q, φ = 0)
    (i : ι) {M : D} (hM : P M) {m : ℤ} (hm : m < -(a + n + d)) :
    IsZero ((H i).obj ((r.obj M)⟦m⟧)) := by
  have key := isZero_shift_of_embeddings (fun i => r ⋙ H i) (P := P) (b := -(a + n + d))
    (fun i => (hH i).imp fun b hb X hX m hm =>
      (hb _ (by simpa using t.ge_rightAdjoint T adj' hc (hP X hX)) m hm).of_iso
        ((H i).mapIso ((r.commShiftIso m).app X)))
    (fun M hM => ?_) i hM hm
  · exact key.of_iso ((H i).mapIso ((r.commShiftIso m).symm.app M))
  · obtain ⟨B, M', f, g, δ, hT, hM', ⟨j⟩, hB⟩ := h M hM
    refine ⟨B, M', f, g, δ, hT, hM', fun i m hm => ?_⟩
    by_contra h₀
    obtain ⟨G, hG, φ, hφ⟩ := hU i (e.obj B) m fun h => h₀ (h.of_iso ((H i).mapIso
      ((r.commShiftIso m).app B ≪≫ (shiftFunctor C m).mapIso j)))
    have : T.IsLE (c.obj G) (a + n) := ⟨hc a G hG⟩
    have := T.isLE_shift (c.obj G) (a + n) (-m) (a + n + m)
    let φ' : B⟦m⟧ ⟶ c.obj G := adj.homEquiv _ _ ((e.commShiftIso m).hom.app B ≫ φ)
    have h₁ : φ'⟦-m⟧' = 0 := (cancel_epi ((shiftFunctorCompIsoId D m (-m) (by lia)).inv.app B)).1
      ((hB _ _ this.le (by lia) _).trans comp_zero.symm)
    have h₂ : φ' = 0 := (shiftFunctor D (-m)).map_injective (h₁.trans (Functor.map_zero _ _ _).symm)
    have : e.IsLeftAdjoint := ⟨_, ⟨adj⟩⟩
    have h₃ : (e.commShiftIso m).hom.app B ≫ φ = 0 := by
      rw [← (adj.homEquiv _ _).symm_apply_apply ((e.commShiftIso m).hom.app B ≫ φ)]
      exact (congrArg (adj.homEquiv _ _).symm h₂).trans
        ((adj.homEquiv_counit _ _ _).trans (by rw [e.map_zero, zero_comp]))
    exact hφ ((cancel_epi ((e.commShiftIso m).hom.app B)).1 (h₃.trans comp_zero.symm))

end SatakeTheory.MainEquivalence
