/-
Signed exchanges of the upper circles, and their composites with changes of circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.RelatedProducts
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.RestrictedHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SideUniqueness
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopUniqueness
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.ExchangeCorners

/-!
# Signed exchanges

Lower families of circles are given with upper ones of two handlebodies, and torsion generators of
two upper families of different handlebodies stand in the corners of signed triangles and
rectangles.  Then the morphisms of hat tops in such a corner compose with the changes of all
circles.  With one more family of the first handlebody they are unique, and for two paths of the
first pair they differ by the change of the path.

## Main definitions

* `RefinedNotions.SignedNaturality.IsSignedExchange`: the families and their generators.
* `RefinedNotions.SignedNaturality.HasTranslate`: three families with a translate of the second one.

## Main results

* `RefinedNotions.SignedNaturality.IsSignedExchange.comp_first`,
  `RefinedNotions.SignedNaturality.IsSignedExchange.comp_second`,
  `RefinedNotions.SignedNaturality.IsSignedExchange.comp_lower`: exchanges and changes of circles.
* `RefinedNotions.SignedNaturality.HasTranslate.change_comp`: two paths of the first pair.
* `RefinedNotions.SignedNaturality.HasTranslate.eq`: uniqueness.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The families in `T` are lower circles, and those in `T'` and in `T''` are upper circles of two
handlebodies, with sets of generators that changes of circles respect.  Torsion generators of two
upper families of different handlebodies can stand in a corner of signed triangles and in a corner
of rectangles with a change of circles. -/
structure IsSignedExchange {N : ℕ} (D : MultiDiagram N) (m : Fin D.k) (T T' T'' : Set (Fin N))
    (S : ∀ a b : Fin N, Set (D.Generator a b)) : Prop where
  /-- The lower circles and the first upper ones. -/
  fst : IsSideSetting D m .hat T T' S
  /-- The lower circles and the second upper ones. -/
  snd : IsSideSetting D m .hat T T'' S
  /-- The two sets of upper circles. -/
  turn : IsSideSetting D m .minus T' T'' (torsionGenerators D m)
  /-- The torsion generators of two upper families lie in one structure. -/
  hasOneTorsionClass : ∀ j ∈ T', ∀ l ∈ T'', HasOneTorsionClass D m j l
  /-- The triangles. -/
  corner : ∀ i ∈ T, ∀ j ∈ T', ∀ l ∈ T'', IsUpperCorner D m (S i j) (S i l)
  /-- Rectangles with a change of the first upper circles. -/
  first : ∀ i ∈ T, ∀ j ∈ T', ∀ j' ∈ T', ∀ l ∈ T'', j ≠ j' → IsRectangleSetting D (S i j)
    (torsionGenerators D m j j') (torsionGenerators D m j' l) (S i j') (torsionGenerators D m j l)
      (S i l)
  /-- Rectangles with a change of the second upper circles. -/
  second : ∀ i ∈ T, ∀ j ∈ T', ∀ l ∈ T'', ∀ l' ∈ T'', l ≠ l' → IsRectangleSetting D (S i j)
    (torsionGenerators D m j l) (torsionGenerators D m l l') (S i l) (torsionGenerators D m j l')
      (S i l')
  /-- Rectangles with a change of the lower circles. -/
  lower : ∀ i ∈ T, ∀ i' ∈ T, ∀ j ∈ T', ∀ l ∈ T'', i ≠ i' → IsRectangleSetting D
    (torsionGenerators D m i i') (S i' j) (torsionGenerators D m j l) (S i j) (S i' l) (S i l)

/-- **Exchanges** are signed exchanges when the generators of each second pair have one label. -/
theorem IsSignedExchange.of_isExchangeSetting {N : ℕ} {D : MultiDiagram N} {m : Fin D.k}
    {T T' T'' : Set (Fin N)} {S : ∀ a b : Fin N, Set (D.Generator a b)}
    (H : IsExchangeSetting D m .hat T T' T'' S) (Δ : MultiAnalyticData D) {κ : H1 D.Surface}
    (hS : ∀ i ∈ T, ∀ l ∈ T'', S i l ⊆ labelGenerators D m κ i l) :
    IsSignedExchange D m T T' T'' S where
  fst := H.fst
  snd := H.snd
  turn := H.turn
  hasOneTorsionClass _ hj _ hl := H.hasOneTorsionClass hj hl
  corner i hi _ hj l hl := isUpperCorner_exchange H Δ hi hj hl (hS i hi l hl)
  first _ hi _ hj _ hj' _ hl := isRectangleSetting_first H hi hj hj' hl
  second _ hi _ hj _ hl _ hl' := isRectangleSetting_second H hi hj hl hl'
  lower _ hi _ hi' _ hj _ hl := isRectangleSetting_exchange H hi hi' hj hl

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

namespace IsSignedExchange

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {Δ : MultiAnalyticData D}
  {T T' T'' : Set (Fin N)} {S : ∀ a b : Fin N, Set (D.Generator a b)} {i i' j j' l l' : Fin N}
  {W : C(D.Surface, Circle)} {A : Set (Fin D.d → Circle → D.Surface)}
  (H : IsSignedExchange D m T T' T'' S) {P P' R R' Q : D.PathOn}
include H

/-- **Exchanges after changes of the first upper circles.** -/
theorem comp_first (hi : i ∈ T) (hj : j ∈ T') (hj' : j' ∈ T') (hl : l ∈ T'') (hjA : D.curve j ∉ A)
    (hjA' : D.curve j' ∉ A) (hlA : D.curve l ∉ A) {hij : i ≠ j} {hij' : i ≠ j'} {hil : i ≠ l}
    {hjj' : j ≠ j'} {hj'l : j' ≠ l} {hjl : j ≠ l} (hP : Δ.IsRegularPath 3 i j hij P)
    (hP' : Δ.IsRegularPath 3 i j' hij' P') (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S i j)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P' (S i j')).group}
    {φ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P' (S i j')).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i l)).group}
    {φ'' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S i j)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i l)).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjj' P P' φ)
    (hφ' : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hj'l P' R φ')
    (hφ'' : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl P R φ'') :
    φ ≫ φ' = φ'' :=
  hφ.comp_eq (isLawful_twist_absoluteRule _ m) (H.first i hi j hj j' hj' l hl hjj')
    (H.corner i hi j hj l hl) ((hasTopProducts_twist_iff (iff_of_false hjA hjA')
      (iff_of_false hjA hlA)).2 (hasTopProducts_of_lower H.turn (H.hasOneTorsionClass j hj l hl)
        hj hj' hl hjj')) hP hP' hR hφ' hφ''

/-- **Exchanges before changes of the second upper circles.** -/
theorem comp_second (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T'') (hl' : l' ∈ T'') (hjA : D.curve j ∉ A)
    (hlA : D.curve l ∉ A) (hlA' : D.curve l' ∉ A) {hij : i ≠ j} {hil : i ≠ l} {hil' : i ≠ l'}
    {hll' : l ≠ l'} {hjl : j ≠ l} {hjl' : j ≠ l'} (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) (hR' : Δ.IsRegularPath 3 i l' hil' R')
    {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S i j)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i l)).group}
    {φ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i l)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R' (S i l')).group}
    {φ'' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S i j)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R' (S i l')).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl P R φ)
    (hφ' : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hll' R R' φ')
    (hφ'' : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl' P R' φ'') :
    φ ≫ φ' = φ'' :=
  hφ.comp_eq (isLawful_twist_absoluteRule _ m) (H.second i hi j hj l hl l' hl' hll')
    (H.corner i hi j hj l' hl') ((hasTopProducts_twist_iff (iff_of_false hjA hlA)
      (iff_of_false hjA hlA')).2 (hasTopProducts_of_upper H.turn
        (H.hasOneTorsionClass j hj l' hl') hj hl hl' hll')) hP hR hR' hφ' hφ''

/-- **Exchanges commute with changes of the lower circles** when they are unique. -/
theorem comp_lower (hi : i ∈ T) (hi' : i' ∈ T) (hj : j ∈ T') (hl : l ∈ T'') (hiA : D.curve i ∈ A)
    (hiA' : D.curve i' ∈ A) (hlA : D.curve l ∉ A) {hii' : i ≠ i'} {hij : i ≠ j} {hil : i ≠ l}
    {hi'j : i' ≠ j} {hi'l : i' ≠ l} {hjl : j ≠ l} (hP : Δ.IsRegularPath 3 i' j hi'j P)
    (hP' : Δ.IsRegularPath 3 i j hij P') (hR : Δ.IsRegularPath 3 i' l hi'l R)
    (hR' : Δ.IsRegularPath 3 i l hil R')
    (h : ∀ φ φ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P' (S i j)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R' (S i l)).group,
        ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl P' R' φ →
          ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl P' R' φ' → φ = φ')
    {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S i' j)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P' (S i j)).group}
    {φ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i' l)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R' (S i l)).group}
    {ψ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S i' j)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i' l)).group}
    {ψ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P' (S i j)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R' (S i l)).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hii' P P' φ)
    (hφ' : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hii' R R' φ')
    (hψ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl P R ψ)
    (hψ' : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl P' R' ψ') :
    φ ≫ ψ' = ψ ≫ φ' := by
  obtain ⟨χ, χ', hχ, hχ', e⟩ := SignRule.exists_comp_eq_comp (isLawful_twist_absoluteRule _ m)
    (H.lower i hi i' hi' j hj l hl hii') (H.corner i hi j hj l hl)
    (isLowerCorner (H.snd.halfLower hl) Δ hi hi' hii') hP hP' hR hR' hφ hψ
  rw [h _ _ hψ' hχ, eq_lower_of_isSideSetting H.snd hi hi' hl hiA hiA' hlA hR hR' hφ' hχ', e]

/-- **Two paths of the first pair**: the morphisms of hat tops differ by the change of the path,
when there is another family of the first handlebody. -/
theorem change_comp (hi : i ∈ T) (hj : j ∈ T') (hj' : j' ∈ T') (hl : l ∈ T'')
    (hA : ∀ a, a ≠ D.curve i → a ∉ A) (hjj' : j ≠ j') {hij' : i ≠ j'} {hj'l : j' ≠ l} {hil : i ≠ l}
    (hP : Δ.IsRegularPath 3 i j' hij' P) (hP' : Δ.IsRegularPath 3 i j' hij' P')
    (hR : Δ.IsRegularPath 3 i l hil R) (hQ : Δ.IsRegularPath 3 j' l hj'l Q)
    (htop : ((absoluteRule _ _).twist (classTwist W A)).HasHatTop m j' l Q)
    {ψ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S i j')).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P' (S i j')).group}
    (hψ : IsPathChange (classTwist W A) Δ m hij' P P' ψ)
    {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S i j')).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i l)).group}
    {φ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P' (S i j')).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i l)).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hj'l P R φ)
    (hφ' : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hj'l P' R φ') :
    ψ ≫ φ' = φ := by
  have hij := H.fst.ne i hi j hj
  have hA' : ∀ {a}, i ≠ a → D.curve a ∉ A := fun ha => hA _ (curve_ne D ha)
  have hA'' : ∀ a, a ≠ D.curve i → ∀ b, b ≠ D.curve i → (a ∈ A ↔ b ∈ A) := fun a ha b hb =>
    iff_of_false (hA a ha) (hA b hb)
  obtain ⟨B, hB⟩ := exists_regularPath Δ hij
  obtain ⟨U, hU⟩ := exists_regularPath Δ hjj'
  obtain ⟨V, hV⟩ := exists_regularPath Δ (H.turn.ne j hj l hl)
  have HH := H.fst.halfUpper hi
  obtain ⟨ω, hω⟩ := exists_upper hA'' HH hj hj' hjj' hB hP
  have hprod : ((absoluteRule _ _).twist (classTwist W A)).HasTopProducts Δ m j j' l :=
    (hasTopProducts_twist_iff (iff_of_false (hA' hij) (hA' hij'))
      (iff_of_false (hA' hij) (hA' hil))).2 (hasTopProducts_of_lower H.turn
        (H.hasOneTorsionClass j hj l hl) hj hj' hl hjj')
  have := isIso_upper hA'' HH hj hj' (H.fst.matches_upper hi hj hj' hjj')
    (H.fst.matches_upper hi hj' hj hjj'.symm) hB hP hω
  refine SignRule.IsUpperHom.change_comp (H.first i hi j hj j' hj' l hl hjj')
    (H.corner i hi j hj l hl) hB hP hR hV (isUpperCorner HH Δ hj hj' hjj').product hP' hprod ?_ hω
    hψ hφ hφ'
  obtain ⟨t, ht⟩ := (hasTops_of_isHalfSetting Δ HH W hA'').hasHatTop hj hj' hU
  obtain ⟨u, hu⟩ := htop
  obtain ⟨J, rfl, rfl, rfl⟩ := exists_paths_eq hjj' hj'l U Q V
  obtain ⟨K, hK⟩ := exists_regularFamily hU hQ hV
  exact ⟨_, hprod hU hQ hV hK ht hu⟩

end IsSignedExchange

/-- With one more translate of the second family and smaller data, the three families of `M` are a
signed exchange, in which `S₁` and `S₂` are the generators of their pairs. -/
def HasTranslate {M : MultiDiagram 3} (m : Fin M.k) (Δ : MultiAnalyticData M)
    (S₁ : Set (M.Generator 0 1)) (S₂ : Set (M.Generator 0 2)) : Prop :=
  ∃ (c : _) (h : M.IsFurtherFamily c) (Δ' : MultiAnalyticData (M.addFamily h))
    (S : ∀ a b : Fin 4, Set ((M.addFamily h).Generator a b)),
    (forgetFamily Δ').metric = Δ.metric ∧ (forgetFamily Δ').nearDiagonal ⊆ Δ.nearDiagonal ∧
      S 0 1 = S₁ ∧ S 0 2 = S₂ ∧ IsSignedExchange (M.addFamily h) m {0} {1, 3} {2} S

namespace HasTranslate

variable {M : MultiDiagram 3} {m : Fin M.k} {Δ : MultiAnalyticData M} {S₁ : Set (M.Generator 0 1)}
  {S₂ : Set (M.Generator 0 2)} (H : HasTranslate m Δ S₁ S₂) {W : C(M.Surface, Circle)}
  {A : Set (Fin M.d → Circle → M.Surface)} (hA : ∀ a, a ≠ M.curve 0 → a ∉ A) {h01 : (0 : Fin 3) ≠ 1}
  {h12 : (1 : Fin 3) ≠ 2} {h02 : (0 : Fin 3) ≠ 2} {P P' R Q : M.PathOn}
  (hP : Δ.IsRegularPath 3 0 1 h01 P) (hP' : Δ.IsRegularPath 3 0 1 h01 P')
  (hR : Δ.IsRegularPath 3 0 2 h02 R) (hQ : Δ.IsRegularPath 3 1 2 h12 Q)
  (htop : ((absoluteRule _ _).twist (classTwist W A)).HasHatTop m 1 2 Q)
include H hA hP hR hQ htop

include hP' in
/-- **Two paths of the first pair**: the morphisms of hat tops differ by the change of the path. -/
theorem change_comp
    {ψ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P S₁).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P' S₁).group}
    (hψ : IsPathChange (classTwist W A) Δ m h01 P P' ψ)
    {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P S₁).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R S₂).group}
    {φ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P' S₁).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R S₂).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m h12 P R φ)
    (hφ' : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m h12 P' R φ') :
    ψ ≫ φ' = φ := by
  obtain ⟨c, h, Δ', S, hg, hd, rfl, rfl, H⟩ := H
  obtain ⟨K, hK, hm, e⟩ := hψ.of_subset hg hd
  obtain ⟨Q₁, K₁, θ₁, k₁, q₁, r₁, t₁, e₁⟩ := hφ.of_subset hg hd hP hR
  obtain ⟨Q₂, K₂, θ₂, k₂, q₂, r₂, t₂, e₂⟩ := hφ'.of_subset hg hd hP' hR
  replace hP := isRegularPath_of_subset hg hd hP
  replace hP' := isRegularPath_of_subset hg hd hP'
  replace hR := isRegularPath_of_subset hg hd hR
  replace hQ := isRegularPath_of_subset hg hd hQ
  exact H.change_comp (D := M.addFamily h) (Δ := Δ') (i := 0) (j := 3) (j' := 1) (l := 2)
    (W := W) (A := A) rfl (by simp) (by simp) rfl hA (by decide)
    (hij' := by decide) (hj'l := by decide) (hil := by decide)
    ⟨hP.path, hP.regular, hP.regular_reverse⟩ ⟨hP'.path, hP'.regular, hP'.regular_reverse⟩
    ⟨hR.path, hR.regular, hR.regular_reverse⟩ ⟨hQ.path, hQ.regular, hQ.regular_reverse⟩
    (htop.imp fun _ t => ⟨t.1, t.2⟩)
    ⟨K, ⟨⟨hP.path, hP.regular, hP.regular_reverse⟩, ⟨hP'.path, hP'.regular, hP'.regular_reverse⟩,
      hK.joins, hK.isPath, hK.regular⟩, hm, e⟩
    ⟨Q₁, K₁, θ₁, k₁, ⟨q₁.path, q₁.regular, q₁.regular_reverse⟩, r₁, ⟨t₁.1, t₁.2⟩, e₁⟩
    ⟨Q₂, K₂, θ₂, k₂, ⟨q₂.path, q₂.regular, q₂.regular_reverse⟩, r₂, ⟨t₂.1, t₂.2⟩, e₂⟩

/-- **The morphisms of hat tops** between two paths are unique. -/
theorem eq (hc : IsUpperCorner M m S₁ S₂)
    {φ φ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P S₁).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R S₂).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m h12 P R φ)
    (hφ' : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m h12 P R φ') : φ = φ' := by
  obtain ⟨ψ, hψ⟩ := exists_isPathChange hc.product.one hc.product.fst (classTwist W A) m hP hP
  exact (H.change_comp hA hP hP hR hQ htop hψ hφ hφ').symm.trans
    (H.change_comp hA hP hP hR hQ htop hψ hφ' hφ')

end HasTranslate

end RefinedNotions.SignedNaturality
