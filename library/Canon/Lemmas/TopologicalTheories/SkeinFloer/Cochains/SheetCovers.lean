/-
The odd cochains of the covers of square roots over an open set with a chosen square root.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Cochains.Sheets
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.LocalCone
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.LogLocus

/-!
# Sheets of the covers of square roots

Over an open `W` with a continuous square root `r` of `φ`, nowhere zero, the cover of square roots
has the sheet `u ↦ (u, r u)`, and its pull-back to the logarithms of `f` the sheet
`(u, w) ↦ (u, r u, w)`.  So the cohomology of the odd cochains at `W` is that of `W`, resp. of
`logLocus f W`; the nearby comparison is pull-back along the projection, restrictions and maps
of bases are pull-backs, and `- r` gives the opposite classes.

## Main results

* `FarTopology.SkeinFloer.isOddPartInclusion_oddInclusion`: the odd part over an open set.
* `FarTopology.SkeinFloer.sqrtSheet`, `FarTopology.SkeinFloer.logSheet` and their compatibilities.
-/

open CategoryTheory Limits Opposite AlgebraicTopology TopologicalSpace

noncomputable section

namespace FarTopology.SkeinFloer

variable {k : Type} [Field k] {U : TopCat.{0}}

/-- The inverse image of `W` in a space over `U`. -/
abbrev spaceOver (q : Over U) (W : Opens U) : TopCat.{0} := ((preimageSpaces U).obj q).obj W

/-- A map over `U` on the inverse images of `W`. -/
abbrev mapOver {q q' : Over U} (g : q ⟶ q') (W : Opens U) : spaceOver q W ⟶ spaceOver q' W :=
  ((preimageSpaces U).map g).app W

variable (k) in
/-- The inclusion of the odd part over `W` in the cochains of the inverse image. -/
def oddInclusion (q : Over U) (τ : q ⟶ q) (W : Opens U) :
    oddPart (cochainsOver k W) q τ ⟶ (cochainFunctor k).obj (op (spaceOver q W)) :=
  kernel.ι _

/-- The odd part over `W` consists of the cochains negated by the deck map. -/
theorem isOddPartInclusion_oddInclusion (q : Over U) (τ : q ⟶ q) (W : Opens U) :
    IsOddPartInclusion (k := k) (mapOver τ W) (oddInclusion k q τ W) := by
  intro i
  let φ := 𝟙 ((cochainsOver k W).obj (op q)) + (cochainsOver k W).map τ.op
  let F := HomologicalComplex.eval (ModuleCat.{0} k) (ComplexShape.up ℤ) i
  let S := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
  have hex := (S.exact_of_f_is_kernel (kernelIsKernel φ)).map F
  have hmono : Mono (F.map (kernel.ι φ)) := inferInstance
  refine ⟨(ModuleCat.mono_iff_injective _).1 hmono, fun x => ⟨?_, fun hx => ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact eq_neg_of_add_eq_zero_right (ConcreteCategory.congr_hom (S.map F).zero y)
  · refine (ShortComplex.moduleCat_exact_iff _).1 hex x ?_
    exact (congrArg (x + ·) hx).trans (add_neg_cancel x)

variable (k) in
/-- A map over `U` acts on odd parts as pull-back. -/
theorem oddPartMap_comp_oddInclusion {q q' : Over U} {τ : q ⟶ q} {τ' : q' ⟶ q'} (g : q' ⟶ q)
    (w : τ' ≫ g = g ≫ τ) (W : Opens U) :
    oddPartMap (cochainsOver k W) g w ≫ oddInclusion k q' τ' W =
      oddInclusion k q τ W ≫ (cochainFunctor k).map (mapOver g W).op :=
  oddPartMap_ι (cochainsOver k W) g w

/-- The inclusion of inverse images. -/
abbrev spaceOverRestrict (q : Over U) {W W' : Opens U} (h : W' ≤ W) :
    spaceOver q W' ⟶ spaceOver q W :=
  ((preimageSpaces U).obj q).map (homOfLE h)

variable (k) in
/-- Restriction of odd parts is pull-back along the inclusion. -/
theorem oddPartRes_comp_oddInclusion (q : Over U) (τ : q ⟶ q) {W W' : Opens U} (h : W' ≤ W) :
    oddPartNat (cochainsOverRes k h) q τ ≫ oddInclusion k q τ W' =
      oddInclusion k q τ W ≫ (cochainFunctor k).map (spaceOverRestrict q h).op :=
  oddPartNat_ι (cochainsOverRes k h) q τ

section Cover

variable {f φ : U → ℂ} {W : Opens U} (r : C(W, ℂ)) (hr : ∀ u, r u ^ 2 = φ u.1)

variable (φ W) in
/-- The projection of the cover of square roots over `W`. -/
def sqrtProj : spaceOver (sqrtCover φ) W ⟶ TopCat.of W :=
  TopCat.ofHom ⟨fun e => ⟨e.1.1.1, e.2⟩, by fun_prop⟩

/-- The sheet of the cover of square roots given by `r`. -/
def sqrtSection : TopCat.of W ⟶ spaceOver (sqrtCover φ) W :=
  TopCat.ofHom ⟨fun u => ⟨⟨(u.1, r u), hr u⟩, u.2⟩, by fun_prop⟩

variable (f φ W) in
/-- The projection of the pulled back cover over `W`. -/
def logProj : spaceOver (logSqrtCover f φ) W ⟶ TopCat.of (logLocus f (W : Set U)) :=
  TopCat.ofHom ⟨fun e => ⟨(e.1.1.1, e.1.1.2.2), e.2, e.1.2.2⟩, by fun_prop⟩

variable (f) in
/-- The sheet of the pulled back cover given by `r`. -/
def logSection : TopCat.of (logLocus f (W : Set U)) ⟶ spaceOver (logSqrtCover f φ) W :=
  TopCat.ofHom
    ⟨fun p => ⟨⟨(p.1.1, r ⟨p.1.1, p.2.1⟩, p.1.2), hr _, p.2.2⟩, p.2.1⟩, by fun_prop⟩

variable [T2Space U] (h0 : ∀ u, r u ≠ 0)

include h0 in
/-- The square root gives a sheet of the cover. -/
theorem isSheet_sqrtSection :
    IsSheet (sqrtProj φ W) (mapOver (sqrtDeck φ) W) (sqrtSection r hr) where
  t2 := inferInstanceAs (T2Space {x : {p : U × ℂ // p.2 ^ 2 = φ p.1} // x.1.1 ∈ W})
  section_proj := rfl
  deck_proj := rfl
  deck_deck := TopCat.ext fun e => Subtype.ext (Subtype.ext (Prod.ext rfl (neg_neg _)))
  cover := fun e => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (e.1.2.trans (hr ⟨e.1.1.1, e.2⟩).symm) with h | h
    · exact Or.inl (Subtype.ext (Subtype.ext (Prod.ext rfl h)))
    · exact Or.inr (Subtype.ext (Subtype.ext (Prod.ext rfl h)))
  free u h := h0 u (CharZero.neg_eq_self_iff.1 (congrArg (fun e => e.1.1.2) h))

include h0 in
/-- The square root gives a sheet of the pulled back cover. -/
theorem isSheet_logSection :
    IsSheet (logProj f φ W) (mapOver (logSqrtDeck f φ) W) (logSection f r hr) where
  t2 := inferInstanceAs
    (T2Space {x : {p : U × ℂ × ℂ // p.2.1 ^ 2 = φ p.1 ∧ Complex.exp p.2.2 = f p.1} //
      x.1.1 ∈ W})
  section_proj := rfl
  deck_proj := rfl
  deck_deck := TopCat.ext fun e =>
    Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext (neg_neg _) rfl)))
  cover := fun e => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (e.1.2.1.trans (hr ⟨e.1.1.1, e.2⟩).symm) with h | h
    · exact Or.inl (Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext h rfl))))
    · exact Or.inr (Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext h rfl))))
  free p h := h0 ⟨p.1.1, p.2.1⟩ (CharZero.neg_eq_self_iff.1 (congrArg (fun e => e.1.1.2.1) h))

variable (k) in
/-- **The odd cochains of the cover of square roots at `W` have the cohomology of `W`.** -/
def sqrtSheet (n : ℕ) : singularCohomologyB k W k n ≃ₗ[k]
    ↥((oddPart (cochainsOver k W) (sqrtCover φ) (sqrtDeck φ)).homology (n : ℤ)) :=
  sheetEquiv (isSheet_sqrtSection r hr h0) (isOddPartInclusion_oddInclusion _ _ W) n

variable (k f) in
/-- **The odd cochains of the pulled back cover at `W` have the cohomology of the logarithms.** -/
def logSheet (n : ℕ) : singularCohomologyB k (logLocus f (W : Set U)) k n ≃ₗ[k]
    ↥((oddPart (cochainsOver k W) (logSqrtCover f φ) (logSqrtDeck f φ)).homology (n : ℤ)) :=
  sheetEquiv (isSheet_logSection r hr h0) (isOddPartInclusion_oddInclusion _ _ W) n

variable (f W) in
/-- The point under a logarithm. -/
def logLocusFst : C(logLocus f (W : Set U), W) := ⟨fun p => ⟨p.1.1, p.2.1⟩, by fun_prop⟩

/-- **The nearby comparison is pull-back along the projection of the logarithms.** -/
theorem homologyMap_sqrtSheet (n : ℕ) (c : singularCohomologyB k W k n) :
    HomologicalComplex.homologyMap (localComparison k f φ W) (n : ℤ) (sqrtSheet k r hr h0 n c) =
      logSheet k f r hr h0 n (singularCohomologyB.map k k n (logLocusFst f W) c) :=
  homologyMap_sheetEquiv _ _ _ _ (mapOver (logProjection f φ) W)
    (TopCat.ofHom (logLocusFst f W)) rfl _ (oddPartMap_comp_oddInclusion k _ _ W) n c

/-- The classes of the opposite square root are opposite. -/
theorem sqrtSheet_neg (hr' : ∀ u, (-r) u ^ 2 = φ u.1) (h0' : ∀ u, (-r) u ≠ 0) (n : ℕ)
    (c : singularCohomologyB k W k n) :
    sqrtSheet k (-r) hr' h0' n c = -sqrtSheet k r hr h0 n c :=
  sheetEquiv_otherSheet (isSheet_sqrtSection r hr h0) (isOddPartInclusion_oddInclusion _ _ W) n c

/-- The classes of the opposite square root on the logarithms are opposite. -/
theorem logSheet_neg (hr' : ∀ u, (-r) u ^ 2 = φ u.1) (h0' : ∀ u, (-r) u ≠ 0) (n : ℕ)
    (c : singularCohomologyB k (logLocus f (W : Set U)) k n) :
    logSheet k f (-r) hr' h0' n c = -logSheet k f r hr h0 n c :=
  sheetEquiv_otherSheet (isSheet_logSection r hr h0) (isOddPartInclusion_oddInclusion _ _ W) n c

variable {W' : Opens U} (h : W' ≤ W) (r' : C(W', ℂ)) (hr' : ∀ u, r' u ^ 2 = φ u.1)
  (h0' : ∀ u, r' u ≠ 0) (hrr : ∀ u : W', r' u = r ⟨u.1, h u.2⟩)

include hrr

end Cover

section BaseChange

variable {U' : TopCat.{0}} (G : U' ⟶ U) {W : Opens U} {W' : Opens U'}
  (hW : Set.MapsTo G W' W)

/-- The map over `G` of the inverse images of open sets, induced by a map of spaces over the
bases. -/
def spaceOverMap {q : Over U} {q' : Over U'} (g : (Over.map G).obj q' ⟶ q) :
    spaceOver q' W' ⟶ spaceOver q W :=
  TopCat.ofHom ⟨fun e => ⟨g.left e.1, by
    have h : q.hom (g.left e.1) = G (q'.hom e.1) := ConcreteCategory.congr_hom (Over.w g) e.1
    show q.hom (g.left e.1) ∈ W
    rw [h]
    exact hW e.2⟩, by fun_prop⟩

variable [T2Space U] [T2Space U'] {f φ : U → ℂ} {f' φ' : U' → ℂ}
  (hf : ∀ u, f' u = f (G u)) (hφ : ∀ u, φ' u = φ (G u))
  (r : C(W, ℂ)) (hr : ∀ u, r u ^ 2 = φ u.1) (h0 : ∀ u, r u ≠ 0)
  (r' : C(W', ℂ)) (hr' : ∀ u, r' u ^ 2 = φ' u.1) (h0' : ∀ u, r' u ≠ 0)
  (hrr : ∀ u : W', r' u = r ⟨G u.1, hW u.2⟩)

include hrr

/-- **Naturality in the base**: a map of odd parts induced by the map of covers over `G` carries
the classes of `r` to the pulled back classes of `r ∘ G`. -/
theorem baseChange_sqrtSheet
    (m : oddPart (cochainsOver k W) (sqrtCover φ) (sqrtDeck φ) ⟶
      oddPart (cochainsOver k W') (sqrtCover φ') (sqrtDeck φ'))
    (hm : m ≫ oddInclusion k _ _ W' = oddInclusion k _ _ W ≫
      (cochainFunctor k).map (spaceOverMap G hW (sqrtCoverMap G hφ)).op)
    (n : ℕ) (c : singularCohomologyB k W k n) :
    HomologicalComplex.homologyMap m (n : ℤ) (sqrtSheet k r hr h0 n c) =
      sqrtSheet k r' hr' h0' n (singularCohomologyB.map k k n
        ⟨fun u => ⟨G u.1, hW u.2⟩, by fun_prop⟩ c) :=
  homologyMap_sheetEquiv (isSheet_sqrtSection r hr h0) (isOddPartInclusion_oddInclusion _ _ W)
    (isSheet_sqrtSection r' hr' h0') (isOddPartInclusion_oddInclusion _ _ W')
    (spaceOverMap G hW (sqrtCoverMap G hφ))
    (TopCat.ofHom ⟨fun u => ⟨G u.1, hW u.2⟩, by fun_prop⟩)
    (TopCat.ext fun u => Subtype.ext (Subtype.ext (Prod.ext rfl (by exact hrr u)))) m hm n c

/-- **Naturality in the base for the pulled back cover.** -/
theorem baseChange_logSheet
    (m : oddPart (cochainsOver k W) (logSqrtCover f φ) (logSqrtDeck f φ) ⟶
      oddPart (cochainsOver k W') (logSqrtCover f' φ') (logSqrtDeck f' φ'))
    (hm : m ≫ oddInclusion k _ _ W' = oddInclusion k _ _ W ≫
      (cochainFunctor k).map (spaceOverMap G hW (logSqrtCoverMap G hf hφ)).op)
    (n : ℕ) (c : singularCohomologyB k (logLocus f (W : Set U)) k n) :
    HomologicalComplex.homologyMap m (n : ℤ) (logSheet k f r hr h0 n c) =
      logSheet k f' r' hr' h0' n (singularCohomologyB.map k k n
        (logLocusMap G.hom hW fun u _ => hf u) c) :=
  homologyMap_sheetEquiv (isSheet_logSection r hr h0) (isOddPartInclusion_oddInclusion _ _ W)
    (isSheet_logSection r' hr' h0') (isOddPartInclusion_oddInclusion _ _ W')
    (spaceOverMap G hW (logSqrtCoverMap G hf hφ))
    (TopCat.ofHom (logLocusMap G.hom hW fun u _ => hf u))
    (TopCat.ext fun p => Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext (by exact hrr _) rfl))))
    m hm n c

end BaseChange

end FarTopology.SkeinFloer
