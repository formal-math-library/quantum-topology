/-
Exchanges of circles of an admissible multi-diagram, in flavours without negative levels.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.TopProducts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryExchanges

/-!
# Exchanges in flavours without negative levels

Let lower families of circles of an admissible multi-diagram be given with upper families of two
handlebodies, between which there are top generators.  The triangle maps from the first upper
circles to the second ones, the *exchanges*, commute up to homotopy with changes of all the circles.
In a flavour without negative levels this needs no condition on the windings of the circles, and it
holds for all sets of generators that the changes of circles respect.

## Main definitions

* `RefinedNotions.IsHatExchange`: the families and their generators.

## Main results

* `RefinedNotions.IsHatExchange.areExchangeMaps`: exchanges and changes of circles.
* `RefinedNotions.IsHatExchange.isExchangeRule`: the same on all marked surfaces.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FurtherProofs.ContactClass FurtherTheory.FloerNaturality.Associativity
open FloerAnalysis.FlavourLevels (IsClassClosed convolve restrictCoeff)
open scoped ENNReal

noncomputable section

namespace RefinedNotions

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour} {i i' j j' l l' o : Fin N}

/-- The discs between torsion generators of an admissible multi-diagram. -/
theorem isDiscSetting_torsionGenerators (hk : D.k = 1) (hD : D.IsAdmissible) (m : Fin D.k)
    (hij : i ≠ j) (f : Flavour) :
    IsDiscSetting (D.pair i j hij) f (torsionGenerators D m i j) :=
  (isSideSetting_torsionGenerators (T := {i}) (T' := {j}) hk hD
    (by rintro _ rfl _ rfl; exact hij) (by rintro _ rfl _ rfl; exact .refl)
    (by rintro _ rfl _ rfl; exact .refl)).isDiscSetting rfl rfl hij

/-- **The antichains of domains** of an admissible multi-diagram with torsion generators at the
second vertex and closed sets at the others, for a flavour without negative levels. -/
theorem isProductSetting_of_isClassClosed (hk : D.k = 1) (hD : D.IsAdmissible) (m : Fin D.k)
    {hij : i ≠ j} (hjl : j ≠ l) {hil : i ≠ l} {S : Set (D.Generator i j)}
    {S' : Set (D.Generator i l)} (hS : IsClassClosed (D.pair i j hij) S)
    (hS' : IsClassClosed (D.pair i l hil) S') (hf : (-1 : ℤ) ∉ f.levels) :
    IsProductSetting D m f .minus f S (torsionGenerators D m j l) S' :=
  have H := isProductSetting_of_isAdmissible hk hD m hij hjl hil hS hf
  { ne := H.ne
    one := hk
    fst := H.fst
    snd := H.snd
    top := ⟨hS', fun x _ y _ => H.top.antichain x trivial y trivial, fun h => absurd h hf⟩
    triangles := fun x hx y hy v _ => H.triangles x hx y hy v trivial
    finite := fun h => absurd h hf }

section Homotopies

variable {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))] {hij : i ≠ j} {hjl : j ≠ l} {hlo : l ≠ o}
  {hil : i ≠ l} {hjo : j ≠ o} {hio : i ≠ o} {J : Fin N → Fin N → D.PathOn}
  {K₁ K₂ K₃ K₄ : D.FamilyOn} (hJ : IsRegularQuadruple Δ hij hjl hlo hil hjo hio J K₁ K₂ K₃ K₄)
  (hk : D.k = 1) (hD : D.IsAdmissible) (hf : (-1 : ℤ) ∉ f.levels)
include hJ hk hD hf

/-- **Associativity** with top generators in the last corners. -/
theorem areHomotopicCoefficients_right_of_isAdmissible {S : Set (D.Generator i j)}
    {S' : Set (D.Generator i o)} (hS : IsClassClosed (D.pair i j hij) S)
    (hS' : IsClassClosed (D.pair i o hio) S')
    (H : IsProductSetting D m .minus .minus .minus (torsionGenerators D m j l)
      (torsionGenerators D m l o) (torsionGenerators D m j o))
    (hjo' : ∀ y ∈ torsionGenerators D m j l, ∀ z ∈ torsionGenerators D m l o, ∀ q,
      Nonempty (D.TriClass y z q) → q ∈ torsionGenerators D m j o)
    {t : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    {u : D.Generator l o × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (ht : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) t)
    (hu : IsTopGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m) (J l o) u) :
    AreHomotopicCoefficients f (restrictCoeff (discs m (J i j)) S S)
      (restrictCoeff (discs m (J i o)) S' S')
      (restrictCoeff (rightProduct m K₄ (levelMap (rightProduct m K₃ u) (Iic 0) t)) S S')
      (restrictCoeff (convolve (rightProduct m K₁ t) (rightProduct m K₂ u)) S S') := by
  have he := injective_vec hij hjl hlo hil hjo hio
  have hn : 2 ≤ 4 := by norm_num
  obtain ⟨A, hA⟩ := exists_isAssociator_face hk m hij hjl hlo hil hjo hio hJ.ij hJ.il hJ.io hJ.jl
    hJ.jo hJ.lo hJ.ijl hJ.ilo hJ.jlo hJ.ijo
  have mt := mem_torsionGenerators_of_isTopGenerator ht
  have mu := mem_torsionGenerators_of_isTopGenerator hu
  exact areHomotopicCoefficients_product (D := D.face _ he hn) (f := f)
    (Δ := Δ.face _ he hn) (i := 0) (j := 1) (l := 2) (o := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hA hJ.ijl hJ.ilo hJ.jlo hJ.ijo
    (respectsBlock_discs hij hS m (J i j)) (respectsBlock_discs hio hS' m (J i o)) t u
    (sum_discs_of_isTopGenerator H.fst hk hJ.jl ht)
    (sum_discs_of_isTopGenerator H.snd hk hJ.lo hu)
    (fun y hy q => finite_setOf_cornerSum_ne_zero u (fun y z q n => triangles_of_neg hJ.jlo m y z q)
      fun z hz => finite_triangles_of_isProductSetting H (by simp [Flavour.minus]) hJ.jlo
        (mt y hy) (mu z hz) (hjo' _ (mt y hy) _ (mu z hz)) q)
    (fun x _ y _ z _ v _ => hasRectangleAntichain_of_isAdmissible (D := D.face _ he hn)
      (i := 0) (j := 1) (l := 2) (o := 3) (isAdmissible_face hD he hn) (by decide) (by decide)
      (by decide) (by decide) x y.1 z.1 v) fun h => absurd h hf

/-- **Associativity** with top generators in the first and in the last corner. -/
theorem areHomotopicCoefficients_outer_of_isAdmissible {S : Set (D.Generator j l)}
    {S' : Set (D.Generator i o)} (hS : IsClassClosed (D.pair j l hjl) S)
    (hS' : IsClassClosed (D.pair i o hio) S') {t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    {u : D.Generator l o × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) (J i j) t)
    (hu : IsTopGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m) (J l o) u) :
    AreHomotopicCoefficients f (restrictCoeff (discs m (J j l)) S S)
      (restrictCoeff (discs m (J i o)) S' S')
      (restrictCoeff (convolve (leftProduct m K₁ t) (rightProduct m K₂ u)) S S')
      (restrictCoeff (convolve (rightProduct m K₃ u) (leftProduct m K₄ t)) S S') := by
  have he := injective_vec hij hjl hlo hil hjo hio
  have hn : 2 ≤ 4 := by norm_num
  obtain ⟨A, hA⟩ := exists_isAssociator_face hk m hij hjl hlo hil hjo hio hJ.ij hJ.il hJ.io hJ.jl
    hJ.jo hJ.lo hJ.ijl hJ.ilo hJ.jlo hJ.ijo
  exact areHomotopicCoefficients_outer (D := D.face _ he hn) (f := f)
    (Δ := Δ.face _ he hn) (i := 0) (j := 1) (l := 2) (o := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hA hJ.ijl hJ.ilo hJ.jlo hJ.ijo
    (respectsBlock_discs hjl hS m (J j l)) (respectsBlock_discs hio hS' m (J i o)) t u
    (sum_discs_of_isTopGenerator (isDiscSetting_torsionGenerators hk hD m hij _) hk hJ.ij ht)
    (sum_discs_of_isTopGenerator (isDiscSetting_torsionGenerators hk hD m hlo _) hk hJ.lo hu)
    (fun y _ x _ z _ v _ => hasRectangleAntichain_of_isAdmissible (D := D.face _ he hn)
      (i := 0) (j := 1) (l := 2) (o := 3) (isAdmissible_face hD he hn) (by decide) (by decide)
      (by decide) (by decide) x.1 y z.1 v) fun h => absurd h hf

end Homotopies

variable {T T' T'' : Set (Fin N)} {S : ∀ a b : Fin N, Set (D.Generator a b)}

/-- The families in `T` are lower circles of an admissible multi-diagram, those in `T'` and in `T''`
upper circles of two handlebodies, with sets of generators that changes of circles respect, for a
flavour without negative levels. -/
structure IsHatExchange (D : MultiDiagram N) (m : Fin D.k) (f : Flavour) (T T' T'' : Set (Fin N))
    (S : ∀ a b : Fin N, Set (D.Generator a b)) : Prop where
  /-- There are no negative levels. -/
  levels : (-1 : ℤ) ∉ f.levels
  /-- The multi-diagram is admissible. -/
  admissible : D.IsAdmissible
  /-- The lower circles and the first upper ones. -/
  fst : IsSideSetting D m f T T' S
  /-- The lower circles and the second upper ones. -/
  snd : IsSideSetting D m f T T'' S
  /-- The two handlebodies have different families. -/
  ne : ∀ b ∈ T', ∀ b' ∈ T'', b ≠ b'

namespace IsHatExchange

variable (H : IsHatExchange D m f T T' T'' S)
include H

/-- The upper circles of the two handlebodies. -/
theorem turn : IsSideSetting D m .minus T' T'' (torsionGenerators D m) :=
  isSideSetting_torsionGenerators H.fst.one H.admissible H.ne H.fst.upper.joined H.snd.upper.joined

/-- **The antichains of an exchange.** -/
theorem product (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T'') :
    IsProductSetting D m f .minus f (S i j) (torsionGenerators D m j l) (S i l) :=
  isProductSetting_of_isClassClosed H.fst.one H.admissible m (H.ne j hj l hl)
    (H.fst.closed i hi j hj (H.fst.ne i hi j hj)) (H.snd.closed i hi l hl (H.snd.ne i hi l hl))
    H.levels

/-- **Exchanges commute with changes of circles.** -/
theorem areExchangeMaps {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]
    (htop : HaveTops Δ m T' T'') : AreExchangeMaps Δ m f T T' T'' S where
  comp_first {i j j' l} P P' R hi hj hj' hl hij hij' hil hjj' hj'l hjl hP hP' hR φ φ' φ'' hφ hφ'
      hφ'' := by
    obtain ⟨Q, hQ⟩ := exists_regularPath Δ hj'l
    obtain ⟨θ, hθ⟩ := htop j' hj' l hl hj'l Q hQ
    obtain ⟨Q', hQ'⟩ := exists_regularPath Δ hjl
    obtain ⟨θ', hθ', -⟩ := htop j hj l hl hjl Q' hQ'
    have H₃ := H.turn.product_lower Δ hj hj' hl hjj'
    have htors := fun y hy z hz q ψ => (H.turn.mem_lower j hj j' hj' l hl hjj' y hy z q ψ).1 hz
    exact comp_upper_of_homotopic (H.fst.product_upper Δ hi hj hj' hjj') (H.product hi hj' hl)
      H₃ (H.product hi hj hl) htors (fun x hx p v _ y hy z _ ψ _ =>
        (H.fst.mem_upper i hi j hj j' hj' hjj' y hy x p ψ).1 hx)
      (fun hJ ht hu => areHomotopicCoefficients_right_of_isAdmissible hJ H.fst.one H.admissible
        H.levels (H.fst.closed i hi j hj hij) (H.snd.closed i hi l hl hil) H₃ htors ht hu)
      (((H.turn.halfLower hl).hasTopProduct_lower hj hj' hjj' hj'l hjl hθ' hQ hθ).hasTopImage H₃
        htors) hP hP' hR hφ hφ' hφ''
  comp_second {i j l l'} P R R' hi hj hl hl' hij hil hil' hll' hjl hjl' hP hR hR' φ φ' φ'' hφ hφ'
      hφ'' := by
    obtain ⟨Q, hQ⟩ := exists_regularPath Δ hjl
    obtain ⟨θ, hθ⟩ := htop j hj l hl hjl Q hQ
    obtain ⟨Q', hQ'⟩ := exists_regularPath Δ hjl'
    obtain ⟨θ', hθ', -⟩ := htop j hj l' hl' hjl' Q' hQ'
    have H₃ := H.turn.product_upper Δ hj hl hl' hll'
    have htors := fun y hy z hz q ψ => (H.turn.mem_upper j hj l hl l' hl' hll' z hz y q ψ).1 hy
    exact comp_upper_of_homotopic (H.product hi hj hl) (H.snd.product_upper Δ hi hl hl' hll') H₃
      (H.product hi hj hl') htors (fun x _ p v hv y _ z hz _ ψ =>
        (H.snd.mem_upper i hi l hl l' hl' hll' z hz p v ψ).2 hv)
      (fun hJ ht hu => areHomotopicCoefficients_right_of_isAdmissible hJ H.fst.one H.admissible
        H.levels (H.fst.closed i hi j hj hij) (H.snd.closed i hi l' hl' hil') H₃ htors ht hu)
      (((H.turn.halfUpper hj).hasTopProduct_upper hl hl' hjl hll' hjl' hθ' hQ hθ).hasTopImage H₃
        htors) hP hR hR' hφ hφ' hφ''
  comp_lower {i i' j l} P P' R R' hi hi' hj hl hii' hij hil hi'j hi'l hjl hP hP' hR hR' φ φ' ψ ψ' hφ
      hφ' hψ hψ' :=
    comp_comm_of_homotopic (H.fst.product_lower Δ hi hi' hj hii') (H.product hi hj hl)
      (H.product hi' hj hl) (H.snd.product_lower Δ hi hi' hl hii')
      (fun hJ ht hu => areHomotopicCoefficients_outer_of_isAdmissible hJ H.fst.one H.admissible
        H.levels (H.fst.closed i' hi' j hj hi'j) (H.snd.closed i hi l hl hil) ht hu)
      (fun y hy p v _ x hx z _ ψ _ => (H.fst.mem_lower i hi i' hi' j hj hii' x hx y p ψ).1 hy)
      (fun y _ p v hv x hx z _ _ ψ => (H.snd.mem_lower i hi i' hi' l hl hii' x hx p v ψ).2 hv)
      (fun hQ => H.fst.lower.exists_isTopGenerator H.fst.one hii' hi hi' hQ)
      (fun hQ => htop j hj l hl hjl _ hQ) hP hP' hR hR' hφ hφ' hψ hψ'

/-- The families on a marked surface. -/
theorem marked (Z : MarkedSurface D.Surface) :
    IsHatExchange (markedMulti D Z) m f T T' T'' fun a b => markedPoint D Z a b '' S a b :=
  ⟨H.levels, isAdmissible_marked H.admissible Z, H.fst.marked Z, H.snd.marked Z, H.ne⟩

/-- **Exchanges on all marked surfaces.** -/
theorem isExchangeRule [Fact (1 ≤ (3 : ℝ≥0∞))]
    (htop : ∀ Z (Δ : MultiAnalyticData D), HaveTops (markedMultiData Z Δ) m T' T'') :
    IsExchangeRule D m f T T' T'' S where
  fst := H.fst
  snd := H.snd
  corner _ hi j hj l hl hjl := ⟨fun Z => (H.marked Z).product hi hj hl,
    hasDomainOrder_of_hasDomainGuard m hjl
      (H.turn.strong (mem_Iio.2 neg_one_lt_zero) j hj l hl), fun Z Δ Q hQ =>
        htop Z Δ j hj l hl hjl Q hQ⟩
  maps Z Δ := (H.marked Z).areExchangeMaps (htop Z Δ)

end IsHatExchange

end RefinedNotions

end
