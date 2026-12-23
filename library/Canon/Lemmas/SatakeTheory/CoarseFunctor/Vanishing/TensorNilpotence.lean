import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.DiagonalFunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.NaturalNilpotence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TelescopeHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Sheaves with zeros and with poles on a curve act alike up to nilpotent maps

Let crystals `X` on a curve act on a triangulated category by exact functors `T X` with right
adjoints `R X`, and let `N a` be the crystal of sections with poles of order at most `a` at the ends
of an affine open subset. The inclusion of `N (-n)` in `N n` gives natural maps from an object `y`
to `R (N (-n)) (T (N n) y)`. On each compact object a power of one of these maps is zero.

The homology of the objects is detected on charts, where it consists of finitely generated modules
over noetherian rings. There the maps are given by the class of the diagonal of the affine curve,
which vanishes because the functions on the curve act on it in the same way through both variables
while derivations act through one of them.

## Main results

* `SatakeTheory.CoarseFunctor.exists_toIterate_poleMap_eq_zero`: a power of the map vanishes.
-/

universe w v u v' u' t t'

open CategoryTheory Functor Limits Opposite Pretriangulated Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Adjoint

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {T : D ⥤ C ⥤ C}
  {R : D → C ⥤ C} (adj : ∀ X, T.obj X ⊣ R X)

/-- Right adjoints of the values of a functor are functorial. -/
@[simps]
def rightAdjoints : Dᵒᵖ ⥤ C ⥤ C where
  obj X := R X.unop
  map f := conjugateEquiv (adj _) (adj _) (T.map f.unop)

/-- The map from an object to a value of the functor under a right adjoint. -/
def unitMap {X' X : D} (α : X' ⟶ X) : 𝟭 C ⟶ T.obj X ⋙ R X' :=
  (adj X').unit ≫ whiskerRight (T.map α) (R X')

/-- The maps for a composition of maps factor through those of its middle part. -/
theorem exists_unitMap_comp {X'' X' X X₀ : D} (β : X'' ⟶ X') (α : X' ⟶ X) (γ : X ⟶ X₀) :
    ∃ m : T.obj X ⋙ R X' ⟶ T.obj X₀ ⋙ R X'', unitMap adj α ≫ m = unitMap adj (β ≫ α ≫ γ) := by
  refine ⟨T.map γ ◫ conjugateEquiv (adj _) (adj _) (T.map β), ?_⟩
  ext M
  have h := unit_conjugateEquiv (adj X') (adj X'') (T.map β) M
  simp only [unitMap, NatTrans.comp_app, whiskerRight_app, NatTrans.hcomp_app, Category.assoc,
    T.map_comp, (R X'').map_comp]
  rw [← reassoc_of% h, NatTrans.naturality_assoc]

variable {E : Type t} [Ring E] (H : C ⥤ ModuleCat.{t} E) (M : C)

/-- The homology of the values of a functor under the right adjoints. -/
abbrev pairHomology : Dᵒᵖ ⥤ D ⥤ ModuleCat.{t} E :=
  rightAdjoints adj ⋙ (whiskeringRight C C (ModuleCat E)).obj H ⋙
    (whiskeringLeft D C (ModuleCat E)).obj (T.flip.obj M)

/-- The classes given by the units are natural. -/
theorem pairHomology_unit (z : H.obj M) ⦃X' X : D⦄ (α : X' ⟶ X) :
    ((pairHomology adj H M).map α.op).app X (H.map ((adj X).unit.app M) z) =
      ((pairHomology adj H M).obj (op X')).map α (H.map ((adj X').unit.app M) z) := by
  have := congr(H.map $(unit_conjugateEquiv (adj X) (adj X') (T.map α) M) z)
  rw [H.map_comp, H.map_comp] at this
  exact this

variable (N : ℤ ⥤ D)

/-- The map from an object `y` to `R (N (-n)) (T (N n) y)`. -/
def poleMap (n : ℕ) : 𝟭 C ⟶ T.obj (N.obj n) ⋙ R (N.obj (-n)) :=
  unitMap adj (N.map (homOfLE ((neg_nonpos.2 n.cast_nonneg).trans n.cast_nonneg)))

/-- The steps of a sequence compose to its maps. -/
theorem stepTo_nextMap [Preadditive D] {n m : ℕ} (h : n ≤ m) :
    stepTo (fun n : ℕ ↦ N.obj n) (nextMap N) n m = N.map (homOfLE (Int.ofNat_le.2 h)) := by
  induction h with
  | refl => exact (stepTo_self _ _ _).trans (N.map_id _).symm
  | @step m h ih =>
    rw [← stepTo_comp _ _ h, ih]
    exact (N.map_comp _ _).symm

end Adjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

instance {E : Type t} [Ring E] (H : C ⥤ ModuleCat.{t} E) [H.IsHomological] :
    (H ⋙ forget₂ (ModuleCat E) AddCommGrpCat).IsHomological where
  exact T hT := (H.map_distinguished_exact T hT).map (forget₂ (ModuleCat E) AddCommGrpCat)

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasCoproducts.{w} D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {T : D ⥤ C ⥤ C} [∀ M, (T.flip.obj M).CommShift ℤ] [∀ M, (T.flip.obj M).IsTriangulated]
  [∀ M, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (T.flip.obj M)]
  {R : D → C ⥤ C} [∀ X, (R X).CommShift ℤ] [∀ X, (R X).IsTriangulated] (adj : ∀ X, T.obj X ⊣ R X)
  {κ : Type t'} {E : κ → Type t} [∀ i, Ring (E i)] [∀ i, IsNoetherianRing (E i)]
  {H : ∀ i, C ⥤ ModuleCat.{t} (E i)} [∀ i, (H i).IsHomological]
  [∀ i, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (H i)]

/-- **Sheaves with zeros and with poles on a curve act alike up to nilpotent maps.** The rings `E i`
and functors `H i` are the differential operators on charts and the cohomology there, `N a` are the
sections with poles of order at most `a`, with union `c`, on which the functions `O` and derivations
`θ i` of the affine curve act. The functions `f i` have poles of order at most `1` and their
derivatives `θ i (f i)` no common zero, and `Z` is the quotient of the sections with poles by their
multiples with a function `t` without other zeros. -/
theorem exists_toIterate_poleMap_eq_zero (hE : ∀ i (n : ℕ), n ≠ 0 → IsUnit (n : E i))
    (hH : ∀ M, (∀ i, IsZero ((H i).obj M)) → IsZero M)
    (hfin : ∀ i M, factorsFiniteSums.{w} C M → Module.Finite (E i) ((H i).obj M)) {N : ℤ ⥤ D}
    [∀ a, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (R (N.obj a))]
    (hT : ∀ a M, factorsFiniteSums.{w} C M → factorsFiniteSums.{w} C ((T.obj (N.obj a)).obj M))
    (hR : ∀ a M, factorsFiniteSums.{w} C M → factorsFiniteSums.{w} C ((R (N.obj a)).obj M))
    (c : Cocone N) {O : Type*} [CommRing O] {j : O →+* End c.pt} {ι : Type*}
    {θ : ι → Derivation ℤ O O} {d : ι → End c.pt} (hd : ∀ i r, d i * j r = j r * d i + j (θ i r))
    {f : ι → O} (hθ : Ideal.span (Set.range fun i ↦ θ i (f i)) = ⊤)
    {F : ι → (predFunctor ⋙ N ⟶ N)}
    (hF : ∀ i a, (F i).app a ≫ c.ι.app a = c.ι.app (a - 1) ≫ j (f i)) {t : O}
    {S : ∀ a : ℕ, N.obj a ⟶ N.obj (a + 1 : ℕ)}
    (hS : ∀ a : ℕ, S a ≫ c.ι.app (a + 1 : ℕ) = c.ι.app a ≫ j t) {Z : D}
    (hZ : ∀ M, factorsFiniteSums.{w} C M → factorsFiniteSums.{w} C ((T.obj Z).obj M))
    {r : ∀ a : ℕ, N.obj a ⟶ Z} (hr : ∀ a, nextMap N a ≫ r (a + 1) = r a)
    (hSr : ∀ a, ∃ δ, Triangle.mk (S a) (r (a + 1)) δ ∈ distTriang D)
    (hc : ∃ p δ,
      Triangle.mk (telescopeMap.{w} (fun n : ℕ ↦ N.obj n) (nextMap N)) p δ ∈ distTriang D ∧
        ∀ n : ℕ, Sigma.ι (fun n : ULift.{w} ℕ ↦ N.obj n.down) ⟨n⟩ ≫ p = c.ι.app n)
    {y : C} (hy : factorsFiniteSums.{w} C y) : ∃ n, toIterate (poleMap adj N n) y n = 0 := by
  refine exists_toIterate_eq_zero (poleMap adj N) (fun k n h ↦ ?_)
    (fun i ↦ H i ⋙ forget₂ _ AddCommGrpCat) (fun M hM ↦ hH M fun i ↦ ?_)
    (fun n M hM ↦ hR _ _ (hT _ _ hM)) (fun i M hM z ↦ ?_) hy
  · obtain ⟨m, hm⟩ := exists_unitMap_comp adj
      (N.map (homOfLE (neg_le_neg (Int.ofNat_le.2 h)) : (-n : ℤ) ⟶ -k))
      (N.map (homOfLE ((neg_nonpos.2 k.cast_nonneg).trans k.cast_nonneg)))
      (N.map (homOfLE (Int.ofNat_le.2 h)))
    exact ⟨m, hm.trans (by rw [← N.map_comp, ← N.map_comp]; rfl)⟩
  · exact (IsZero.iff_id_eq_zero _).2
      ((forget₂ (ModuleCat (E i)) AddCommGrpCat).map_injective ((hM i).eq_of_src _ _))
  · let B := pairHomology adj (H i) M
    have hB (X : Dᵒᵖ) : (B.obj X).IsHomological :=
      inferInstanceAs (T.flip.obj M ⋙ R X.unop ⋙ H i).IsHomological
    have hB₀ (a : ℤ) : PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (B.obj (op (N.obj a))) :=
      inferInstanceAs (PreservesColimitsOfShape _ (T.flip.obj M ⋙ R (N.obj a) ⋙ H i))
    have (a : ℕ) : Module.Finite (E i) ((B.obj (op (N.obj 0))).obj (N.obj a)) :=
      hfin i _ (hR _ _ (hT _ _ hM))
    have : Module.Finite (E i) ((B.obj (op (N.obj 0))).obj Z) := hfin i _ (hR _ _ (hZ _ hM))
    obtain ⟨p, δ, hp, hpc⟩ := hc
    have hQ (z : (B.obj (op (N.obj 0))).obj c.pt) :
        ∃ (a : ℕ) (y : _), (B.obj (op (N.obj 0))).map (c.ι.app a) y = z := by
      obtain ⟨n, y, h⟩ := exists_map_telescope_eq hp
        (B.obj (op (N.obj 0)) ⋙ forget₂ (ModuleCat (E i)) AddCommGrpCat) z
      exact ⟨n, y, by rw [← hpc]; exact h⟩
    have hQ₀ (a : ℤ) (y) (hy : (B.obj (op (N.obj a))).map (c.ι.app 0) y = 0) :
        ∃ b : ℕ, (B.obj (op (N.obj a))).map (N.map (homOfLE b.cast_nonneg)) y = 0 := by
      obtain ⟨b, -, h⟩ := exists_map_step_eq_zero hp
        (B.obj (op (N.obj a)) ⋙ forget₂ (ModuleCat (E i)) AddCommGrpCat) (n := 0) (y := y)
        (by rw [hpc]; exact hy)
      rw [stepTo_nextMap N b.zero_le] at h
      exact ⟨b, h⟩
    obtain ⟨n, hn⟩ := exists_map_diagonal_eq_zero (B := B) (hE i)
      (pairHomology_unit adj (H i) M z) c hd hθ hF hS hr
      (fun a ↦ (ShortComplex.moduleCat_exact_iff _).1
        ((B.obj _).map_distinguished_exact _ (hSr a).choose_spec)) hQ hQ₀
    exact ⟨n, (ConcreteCategory.congr_hom ((H i).map_comp _ _) z).trans hn⟩

end SatakeTheory.CoarseFunctor
