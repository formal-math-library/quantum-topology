import Canon.Lemmas.SatakeTheory.Existence.Strata.ClosedParts
import Canon.Lemmas.SatakeTheory.Existence.Strata.OfColours

/-!
# Maps over labels apart

Let triangulated categories over the tuples of colours have strata, and let `J` and `N` be objects
over one colour.  The maps from `J` to `N` are those over the locus where all labels are disjoint,
as soon as `J` has no maps to the parts of `N` supported on a diagonal, nor to their shifts.

## Main definitions and results

* `SatakeTheory.IsSupportedOnDiagonal`: objects supported on the diagonal of two labels.
* `SatakeTheory.HasColourStrata.induction`: the parts on diagonals removed one after the other.
* `SatakeTheory.HasColourStrata.bijective_map_of_supported`: maps over labels apart.
-/

universe v' u' w

open CategoryTheory Limits Pretriangulated InfinityCat LanglandsStatement

namespace SatakeTheory

/-- The identity keeps colours and labels. -/
theorem isUnaryMap_id (X : FactorisationOperad.{w}) : IsUnaryMap (𝟙 X) where
  existsUnique b := ⟨b, rfl, fun _ h => Option.some_injective _ h⟩
  surjective a b h := by
    obtain rfl := Option.some_injective _ h
    exact fun j => ⟨j, rfl⟩
  isHecke_eq a b h := by
    obtain rfl := Option.some_injective _ h
    rfl

/-- The end of a restriction to labels that agree or are disjoint is a stratum. -/
theorem RestrictsTo.exists_isSeparateAt {X Y : FactorisationOperad.{w}} {a : Fin X.index.card}
    {R : Setoid (X.colour a).Label} {f : X ⟶ Y} (hf : RestrictsTo f a R R) :
    ∃ c, IsSeparateAt Y c := by
  obtain ⟨s, hs, hsu, hR, hC⟩ := hf.exists_label
  refine ⟨s, hsu, le_bot_iff.1 fun {i j} hij => ?_⟩
  obtain ⟨i, rfl⟩ := hf.surjective a s hs i
  obtain ⟨j, rfl⟩ := hf.surjective a s hs j
  exact (hR i j).2 ((hC i j).1 hij)

/-- A restriction that factors through a diagonal keeps its labels in one cluster. -/
theorem RestrictsTo.rel_of_comp_eq {X Y Z U : FactorisationOperad.{w}} {a : Fin X.index.card}
    {i j : (X.colour a).Label} {D R C : Setoid (X.colour a).Label} {e : X ⟶ Y}
    (he : RestrictsTo e a (pairSetoid i j) D) {r : X ⟶ Z} (hr : RestrictsTo r a R C) {e' : Y ⟶ U}
    {r' : Z ⟶ U} (hr' : IsUnaryMap r') (c : Fin U.index.card) (h : e ≫ e' = r ≫ r') : C i j := by
  obtain ⟨s, hs, -, hR, -⟩ := he.exists_label
  obtain ⟨t, ht, htu, -, hC⟩ := hr.exists_label
  obtain ⟨t', htc, -⟩ := hr'.existsUnique c
  obtain rfl := htu t'
  obtain ⟨s', hs', hsc⟩ := FactorisationOperad.exists_of_comp_eq_some
    ((congrArg (fun f : X ⟶ U => f.index a) h).trans (FactorisationOperad.comp_eq_some ht htc))
  obtain rfl := Option.some_injective _ (hs'.symm.trans hs)
  have hl (x : (X.colour a).Label) : r'.label t' c htc (r.label a t' ht x) =
      e'.label s' c hsc (e.label a s' hs x) := by
    have key : ∀ {f g : X ⟶ U} (_ : f = g) (hf : f.index a = some c) (hg : g.index a = some c),
        g.label a c hg x = f.label a c hf x := by
      rintro f _ rfl _ _
      rfl
    exact (FactorisationOperad.Hom.comp_label r r' ht htc x).symm.trans
      ((key h (FactorisationOperad.comp_eq_some hs hsc)
        (FactorisationOperad.comp_eq_some ht htc)).trans
          (FactorisationOperad.Hom.comp_label e e' hs hsc x))
  refine (hC i j).1 (r'.reflects t' c htc _ _ ?_)
  rw [hl, hl, (hR i j).2 (pairSetoid_le.1 le_rfl)]

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {X U : FactorisationOperad.{w}}

variable (T) in
/-- An object over a colour is supported on the diagonal of two labels when it is zero where they
are disjoint. -/
def IsSupportedOnDiagonal {a : Fin X.index.card} (i j : (X.colour a).Label) (G : 𝒯 X) : Prop :=
  ∀ {V : FactorisationOperad.{w}} {r : X ⟶ V} {R C : Setoid (X.colour a).Label},
    RestrictsTo r a R C → ¬ C i j → IsZero ((T r).obj G)

namespace HasColourStrata

variable (h : HasColourStrata T) {a : Fin X.index.card} (ha : ∀ a', a' = a)

include ha

/-- **Removal of the parts on diagonals.** -/
theorem induction {N : 𝒯 X} {P : 𝒯 X → Prop} (h₀ : ∀ {G : 𝒯 X}, h.stratification.IsPartOf G N →
      (∀ {Y : FactorisationOperad.{w}} {f : X ⟶ Y} {i j : (X.colour a).Label},
        (X.colour a).cluster i j → i ≠ j → RestrictsTo f a (pairSetoid i j) (X.colour a).cluster →
          IsZero ((T f).obj G)) → P G)
    (h₁ : ∀ {i j : (X.colour a).Label}, (X.colour a).cluster i j → i ≠ j → ∀ {G A A' : 𝒯 X}
      {g : G ⟶ A} {n : A ⟶ A'} {δ : A' ⟶ G⟦(1 : ℤ)⟧}, Triangle.mk g n δ ∈ distTriang (𝒯 X) →
        h.stratification.IsPartOf G N → IsSupportedOnDiagonal T i j G →
          (∀ {U : FactorisationOperad.{w}} {o : X ⟶ U}, RestrictsTo o a ⊥ ⊥ →
            IsIso ((T o).map n)) → P A' → P A) : P N := by
  refine Stratification.IsPartOf.induction (S := h.stratification) (N₀ := N)
    (fun {G} hG hG' => h₀ hG fun {Y f i j} hij hne hf => ?_)
      (fun {e} he {G A A' g n δ} hT hG hr₀ => ?_) fun _ _ _ => .inl ⟨Iso.refl _⟩
  · obtain ⟨e, he, hf'⟩ := (exists_diagonals X).choose_spec.2 a i j hij hne
    obtain ⟨r, hr, rfl⟩ := hf'.exists_factor hf le_rfl le_rfl
    obtain ⟨i⟩ := h.nonempty_comp e.2 r
    exact ((h.isExact hr).isZero (hG' e he)).of_iso (i.app G).symm
  · obtain ⟨a', i, j, hij, hne, hf⟩ := (exists_diagonals X).choose_spec.1 e he
    obtain rfl := ha a'
    refine h₁ hij hne hT hG (fun {V r R C} hr hC =>
      h.stratification.isZero_of_strata _ fun {W} r' hr' hW => ?_) fun {U o} ho => ?_
    · obtain ⟨ι⟩ := h.nonempty_comp r r'
      exact ((hr₀ (r ≫ r') (hr.toIsUnaryMap.comp hr') hW).resolve_left fun ⟨e', _, he'⟩ =>
        hC (hf.rel_of_comp_eq hr hr' hW.choose he')).1.of_iso (ι.app G)
    · obtain ⟨c, hc⟩ := ho.exists_isSeparateAt
      exact ((hr₀ o ho.toIsUnaryMap ⟨c, hc⟩).resolve_left fun ⟨e', _, he'⟩ => hne
        (hf.rel_of_comp_eq ho (isUnaryMap_id U) c (he'.trans (Category.comp_id o).symm))).2

/-- **Maps are those over labels apart** when there are no maps to the objects supported on a
diagonal, nor to their shifts. -/
theorem bijective_map_of_supported {o : X ⟶ U} (ho : RestrictsTo o a ⊥ ⊥) {J N : 𝒯 X}
    (H : ∀ {i j : (X.colour a).Label}, (X.colour a).cluster i j → i ≠ j → ∀ {G : 𝒯 X},
      h.stratification.IsPartOf G N → IsSupportedOnDiagonal T i j G →
        (∀ φ : J ⟶ G, φ = 0) ∧ ∀ φ : J ⟶ G⟦(1 : ℤ)⟧, φ = 0) :
    Function.Bijective ((T o).map : (J ⟶ N) → ((T o).obj J ⟶ (T o).obj N)) := by
  refine h.induction ha (N := N) (P := fun N =>
    Function.Bijective ((T o).map : (J ⟶ N) → ((T o).obj J ⟶ (T o).obj N)))
      (fun _ hG => h.bijective_map ha ho hG J)
        fun {i j} hij hne {G A A' g n δ} hT hG hG' hn hA' => ?_
  have := hn ho
  have key := hA'.comp (Stratification.bijective_comp_of_triangle hT (H hij hne hG hG').1
    (H hij hne hG hG').2)
  refine ⟨fun φ ψ hφ => key.1 ?_, fun ψ => ?_⟩
  · exact ((T o).map_comp φ n).trans ((congrArg (· ≫ _) hφ).trans ((T o).map_comp ψ n).symm)
  · obtain ⟨φ, hφ⟩ := key.2 (ψ ≫ (T o).map n)
    exact ⟨φ, (cancel_mono ((T o).map n)).1 (((T o).map_comp φ n).symm.trans hφ)⟩

end HasColourStrata

end SatakeTheory
