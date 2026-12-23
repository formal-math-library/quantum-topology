import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateReading
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateSurjective

/-!
# Generation by one class passes along a map smooth and proper on a component

Let `f : X ⟶ Y` with `f^* Q = Q[-d]` and `f^! Q = Q[d]`, and let a closed subset of `Y` be filtered
by closed subsets so that on each difference either every map to the part of `Q[r]` comes from the
smaller one or there is a section into `X` whose boundary receives nothing. Then integration is onto
the part of `Q[r]`, and a class of `M` that reaches every class with supports upstairs gives one
of `f_* M` that does so downstairs.

## Main results

* `SatakeTheory.integratesOnto_of_cells`
* `SatakeTheory.ReadsClasses.of_clopen`
* `SatakeTheory.exists_addEquiv_reaches_of_integratesOnto`,
  `SatakeTheory.exists_addEquiv_reaches_of_clopen`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace Abelian
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsStatement.Strata

noncomputable section

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

section Adjuncts

variable {A B C : Type*} [Category A] [Category B] [Category C] {L : A ⥤ B} {R : B ⥤ A}
  (adj : L ⊣ R) {S : C ⥤ B} {S' : B ⥤ C} (adj' : S ⊣ S') {a : A} {c : C} (e : L.obj a ≅ S.obj c)

/-- Maps under two adjunctions whose left adjoints agree on the sources. -/
def adjunctEquiv (M : B) : (a ⟶ R.obj M) ≃ (c ⟶ S'.obj M) :=
  (adj.homEquiv a M).symm.trans (e.homFromEquiv.trans (adj'.homEquiv c M))

/-- They are natural in the target. -/
theorem adjunctEquiv_comp {M F : B} (x : a ⟶ R.obj M) (β : M ⟶ F) :
    adjunctEquiv adj adj' e F (x ≫ R.map β) = adjunctEquiv adj adj' e M x ≫ S'.map β := by
  simp [adjunctEquiv, Iso.homFromEquiv, adj.homEquiv_naturality_right_symm,
    ← adj'.homEquiv_naturality_right]

/-- They are additive. -/
theorem adjunctEquiv_add [Preadditive A] [Preadditive B] [Preadditive C] [L.Additive] [S.Additive]
    {M : B} (x y : a ⟶ R.obj M) :
    adjunctEquiv adj adj' e M (x + y) =
      adjunctEquiv adj adj' e M x + adjunctEquiv adj adj' e M y := by
  simp [adjunctEquiv, Iso.homFromEquiv]

/-- Generation by a map passes to the maps with the same adjunct. -/
theorem surjective_comp_map_of_adjunct [S'.Full] {M F : B} (x : a ⟶ R.obj M)
    (h : Function.Surjective fun b : S'.obj M ⟶ S'.obj F => adjunctEquiv adj adj' e M x ≫ b) :
    Function.Surjective fun β : M ⟶ F => x ≫ R.map β := fun φ => by
  obtain ⟨b, hb⟩ := h (adjunctEquiv adj adj' e F φ)
  obtain ⟨β, rfl⟩ := S'.map_surjective b
  exact ⟨β, (adjunctEquiv adj adj' e F).injective ((adjunctEquiv_comp adj adj' e x β).trans hb)⟩

/-- The adjunction of a shift with the opposite one. -/
def shiftAdj (D : Type v) [Category.{w} D] [HasShift D ℤ] (n : ℤ) :
    shiftFunctor D (-n) ⊣ shiftFunctor D n :=
  (shiftEquiv D n).symm.toAdjunction

/-- Universality among a class stable under shifts passes to shifts. -/
theorem bijective_comp_shift_map {C : Type v} [Category.{w} C] [HasShift C ℤ]
    (P : ObjectProperty C) (hP : ∀ (K : C) (n : ℤ), P K → P (K⟦n⟧)) {G M : C} {ε : G ⟶ M}
    (hε : ∀ K, P K → Function.Bijective fun a : K ⟶ G => a ≫ ε) (n : ℤ) (K : C) (hK : P K) :
    Function.Bijective fun a : K ⟶ G⟦n⟧ => a ≫ ε⟦n⟧' := by
  let adj := shiftAdj C n
  have := (adj.homEquiv K M).bijective.comp ((hε _ (hP K (-n) hK)).comp
    (adj.homEquiv K G).symm.bijective)
  convert this using 1
  funext a
  exact ((adj.homEquiv_naturality_right ((adj.homEquiv K G).symm a) ε).trans
    (congrArg (· ≫ (shiftFunctor C n).map ε) ((adj.homEquiv K G).apply_symm_apply a))).symm

end Adjuncts

/-- Classes may be read into isomorphic objects. -/
theorem ReadsClasses.of_iso {D : Type v} [Category.{w} D] [Preadditive D] [HasShift D ℤ]
    {S : ObjectProperty D} {Q T T' : D} {E : Type*} [Add E] {p : ℕ}
    {reaches : E → ∀ q r, p + q = r → Prop} (e : T ≅ T') (h : ReadsClasses S Q p reaches T) :
    ReadsClasses S Q p reaches T' := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨θ.trans { e.homToEquiv with map_add' := fun a b => Preadditive.add_comp _ _ _ a b e.hom },
    fun v q r hr G ε hG hε => (hθ v q r hr G ε hG hε).trans ?_⟩
  rw [← EquivLike.surjective_comp e.symm.homFromEquiv]
  refine iff_of_eq (congrArg Function.Surjective (funext fun b => ?_))
  simp [Iso.homFromEquiv, Iso.homToEquiv]

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : Operations H) {X Y : SmoothVariety k}

/-- Integration along `f` from the part of `f^! Q[r]` away from `V` to the part of `Q[r]` away from
`U` reaches every map out of `Q`. -/
def IntegratesOnto (f : X ⟶ Y) (V : X.obj.left.Opens) (U : Y.obj.left.Opens) (Q : H Y) (r : ℤ) :
    Prop :=
  ∃ (G : H Y) (ε : G ⟶ Q⟦r⟧) (F : H X) (δ : F ⟶ (O.pull f).obj (Q⟦r⟧)) (t : (O.push f).obj F ⟶ G),
    O.vanishesOn Y U G ∧
    (∀ K, O.vanishesOn Y U K → Function.Bijective fun a : K ⟶ G => a ≫ ε) ∧
    O.vanishesOn X V F ∧
    (∀ K, O.vanishesOn X V K → Function.Bijective fun a : K ⟶ F => a ≫ δ) ∧
    Function.Surjective fun φ : Q ⟶ (O.push f).obj F => φ ≫ t

/-- Over the closed piece between `U'` and `U` there is a smooth variety with a section into `X`,
closed there, with small closure. -/
def HasSectionOver (f : X ⟶ Y) (V : X.obj.left.Opens) (U' U : Y.obj.left.Opens)
    (small : Closeds X.obj.left → Prop) : Prop :=
  ∃ (S : Closeds X.obj.left) (_ : V ≤ S.compl) (_ : toSchemeHom f ⁻¹ᵁ U' ≤ S.compl)
    (C : SmoothVariety k) (s : C ⟶ restrictOpen X (toSchemeHom f ⁻¹ᵁ U))
    (_ : IsClosedImmersion (toSchemeHom s)) (i : C ⟶ restrictOpen Y U)
    (_ : IsClosedImmersion (toSchemeHom i)),
    s ≫ restrictHom f U _ le_rfl = i ∧
    (∀ p, p ∈ toSchemeHom (openInclusion X (toSchemeHom f ⁻¹ᵁ U)) ⁻¹ᵁ S.compl ↔
      p ∉ Set.range (toSchemeHom s)) ∧
    (∀ p, p ∈ toSchemeHom (openInclusion Y U) ⁻¹ᵁ U' ↔ p ∉ Set.range (toSchemeHom i)) ∧ small S

/-- What is small may be weakened. -/
theorem HasSectionOver.mono {f : X ⟶ Y} {V : X.obj.left.Opens} {U' U : Y.obj.left.Opens}
    {small small' : Closeds X.obj.left → Prop} (hs : ∀ S, small S → small' S)
    (h : HasSectionOver f V U' U small) : HasSectionOver f V U' U small' := by
  obtain ⟨S, h₁, h₂, C, s, h₃, i, h₄, h₅, h₆, h₇, h₈⟩ := h
  exact ⟨S, h₁, h₂, C, s, h₃, i, h₄, h₅, h₆, h₇, hs S h₈⟩

/-- Vanishing on an open is stable under shifts. -/
theorem vanishesOn_shift {V : X.obj.left.Opens} (K : H X) (n : ℤ) (hK : O.vanishesOn X V K) :
    O.vanishesOn X V (K⟦n⟧) :=
  ((shiftFunctor _ n).map_isZero hK).of_iso (((O.pull (openInclusion X V)).commShiftIso n).app K)

section Cells

variable (f : X ⟶ Y) {QX : H X} {QY : H Y} {d : ℤ}
  (eS : (O.star f).obj QY ≅ QX⟦-d⟧) (eP : (O.pull f).obj QY ≅ QX⟦d⟧)

/-- The inverse image `f^! Q[r]` in the degrees of `Q`. -/
def pullShiftIso (r n m : ℤ) (h : r + d + n = m) :
    ((O.pull f).obj (QY⟦r⟧))⟦n⟧ ≅ QX⟦m⟧ :=
  (shiftFunctor _ n).mapIso (((O.pull f).commShiftIso r).app _ ≪≫ (shiftFunctor _ r).mapIso eP ≪≫
      ((shiftFunctorAdd' _ d r (d + r) rfl).app _).symm) ≪≫
    ((shiftFunctorAdd' _ (d + r) n m (by omega)).app _).symm

/-- A part of `f^! Q[r]` is one of `Q` in its own degrees. -/
theorem bijective_comp_pullShiftIso {S : ObjectProperty (H X)} (hS : ∀ K (n : ℤ), S K → S (K⟦n⟧))
    {r n m : ℤ} (h : r + d + n = m) {F : H X} {δ : F ⟶ (O.pull f).obj (QY⟦r⟧)}
    (hδ : ∀ K, S K → Function.Bijective fun a : K ⟶ F => a ≫ δ) (K : H X) (hK : S K) :
    Function.Bijective fun a : K ⟶ F⟦n⟧ => a ≫ δ⟦n⟧' ≫ (pullShiftIso O f eP r n m h).hom := by
  have := ((pullShiftIso O f eP r n m h).homToEquiv (Z := K)).bijective.comp
    (bijective_comp_shift_map S hS hδ n K hK)
  convert this using 1
  funext a
  exact (Category.assoc _ _ _).symm

include eS eP in
/-- **The boundary receives nothing in degree one.** -/
theorem subsingleton_hom_push_shift {r m : ℤ} (h : r + d + (1 + d) = m) (V W : X.obj.left.Opens)
    (hB : ReceivesNothing (O.vanishesOn X (V ⊔ W)) QX (QX⟦m⟧)) {T : H X}
    {θ : T ⟶ (O.pull f).obj (QY⟦r⟧)} (hTV : O.vanishesOn X V T) (hTW : O.vanishesOn X W T)
    (hθ : ∀ K, O.vanishesOn X V K → O.vanishesOn X W K →
      Function.Bijective fun a : K ⟶ T => a ≫ θ) :
    Subsingleton (QY ⟶ ((O.push f).obj T)⟦(1 : ℤ)⟧) := by
  have hsup : O.vanishesOn X (V ⊔ W) T := O.vanishesOn_of_le_iSup
    (U := fun b : Bool => cond b V W)
    (fun p (hp : p ∈ (V : Set X.obj.left) ∪ W) => hp.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩)
    fun b => by cases b <;> assumption
  have := hB _ _ (vanishesOn_shift O T (1 + d) hsup) (bijective_comp_pullShiftIso O f eP
    (vanishesOn_shift O) h fun K hK =>
      hθ K (O.vanishesOn_mono le_sup_left hK) (O.vanishesOn_mono le_sup_right hK))
  exact ((((O.push f).commShiftIso (1 : ℤ)).app T).symm.homToEquiv.trans
    ((adjunctEquiv (O.starAdj f) (shiftAdj (H X) d) eS _).trans
      ((shiftFunctorAdd' _ (1 : ℤ) d (1 + d) rfl).app T).symm.homToEquiv)).subsingleton

include eS eP in
/-- **Integration is surjective when the closed subset is filtered by cells with sections.** -/
theorem integratesOnto_of_cells [IsAlgClosed k] (e : O.bang f ≅ O.push f) {r m : ℤ}
    (h : r + d + (1 + d) = m) {V : X.obj.left.Opens} (U : ℕ → Y.obj.left.Opens) (N : ℕ)
    (h₀ : U 0 = ⊤) (hmono : ∀ n < N, U N ≤ U (n + 1)) (hV : toSchemeHom f ⁻¹ᵁ U N ≤ V)
    (hcell : ∀ n < N,
      FactorsInto (O.vanishesOn Y (U (n + 1))) (O.vanishesOn Y (U n)) QY (QY⟦r⟧) ∨
      HasSectionOver f V (U (n + 1)) (U n) fun S =>
        ReceivesNothing (O.vanishesOn X (S.compl ⊔ toSchemeHom f ⁻¹ᵁ U n)) QX (QX⟦m⟧)) :
    IntegratesOnto O f V (U N) QY r := by
  obtain ⟨G, ε, hG, hε, -⟩ := exists_supportedPart O (U N) (QY⟦r⟧)
  obtain ⟨F, δ, hF, hδ, -⟩ := exists_supportedPart O V ((O.pull f).obj (QY⟦r⟧))
  obtain ⟨t, ht⟩ := (hε _ (O.vanishesOn_push f (O.vanishesOn_mono hV hF))).2
    ((((O.bangAdj f).ofNatIsoLeft e).homEquiv F _).symm δ)
  refine ⟨G, ε, F, δ, t, hG, hε, hF, hδ, surjective_comp_trace O f (U N) hG U N h₀ rfl
    fun n hn a ha => ?_⟩
  rcases hcell n hn with hf | ⟨S, hV', hle, C, s, _, i, _, hsi, hs, hi, hB⟩
  · obtain ⟨G', θ, d', hG', hθ, rfl⟩ := exists_comp_eq_of_pull_map_eq_zero O (U (n + 1)) a ha
    obtain ⟨K, d₁, d₂, hK, rfl⟩ := hf G' (θ ≫ ε) hG' (fun K hK => by
      simpa [Function.comp_def] using (hε K (O.vanishesOn_mono (hmono n hn) hK)).comp (hθ K hK)) d'
    refine ⟨0, ?_⟩
    rw [zero_comp, Functor.map_zero, Functor.map_comp, Functor.map_comp,
      hK.eq_of_tgt ((O.pull (openInclusion Y (U n))).map d₁) 0, zero_comp, zero_comp]
  · exact exists_pull_map_eq_of_section O f (U N) V e hε hδ ht (U (n + 1)) (U n) (hmono n hn)
      S.compl hV' hle s i hsi hs hi (fun T θ hTV hTW hθ =>
        subsingleton_hom_push_shift O f eS eP h S.compl _ hB hTV hTW hθ) a ha

end Cells

section Clopen

variable {W : SmoothVariety k} (j : W ⟶ X) [IsOpenImmersion (toSchemeHom j)]

/-- Maps to a direct image from an open part are maps on it. -/
def openPartEquiv {QX : H X} {QW : H W} (eQ : (O.pull j).obj QX ≅ QW) (T : H W) :
    (QX ⟶ (O.push j).obj T) ≃+ (QW ⟶ T) where
  toEquiv := ((O.openAdj j).homEquiv QX T).symm.trans eQ.homFromEquiv
  map_add' x y := by
    have := (O.openAdj j).left_adjoint_additive
    simp [Iso.homFromEquiv]

/-- They are natural in the target. -/
theorem openPartEquiv_comp {QX : H X} {QW : H W} (eQ : (O.pull j).obj QX ≅ QW) {T G : H W}
    (x : QX ⟶ (O.push j).obj T) (b : T ⟶ G) :
    openPartEquiv O j eQ G (x ≫ (O.push j).map b) = openPartEquiv O j eQ T x ≫ b := by
  simp [openPartEquiv, Iso.homFromEquiv, (O.openAdj j).homEquiv_naturality_right_symm]

variable [IsAlgClosed k] [IsClosedImmersion (toSchemeHom j)] {V : X.obj.left.Opens}
  (hV : ∀ x, x ∈ V ∨ x ∈ Set.range (toSchemeHom j))

include hV in
/-- The direct image of a part on an open and closed part is a part. -/
theorem exists_push_part {M : H X} {N G : H W} (c : (O.pull j).obj M ≅ N) {ε : G ⟶ N}
    (hε : ∀ K, O.vanishesOn W (toSchemeHom j ⁻¹ᵁ V) K →
      Function.Bijective fun a : K ⟶ G => a ≫ ε) :
    ∃ ε' : (O.push j).obj G ⟶ M, ∀ K, O.vanishesOn X V K →
      Function.Bijective fun a : K ⟶ (O.push j).obj G => a ≫ ε' := by
  let adj := (O.bangAdj j).ofNatIsoLeft (O.bangIsoPush_of_isClosedImmersion j).some
  have := O.isIso_openAdj_counit j
  refine ⟨(adj.homEquiv G M).symm (ε ≫ c.inv), fun K hK => ?_⟩
  obtain ⟨K', ⟨e⟩⟩ := exists_iso_push_of_vanishesOn O j
    (U := ⟨(Set.range (toSchemeHom j))ᶜ,
      (toSchemeHom j).isClosedEmbedding.isClosed_range.isOpen_compl⟩)
    (fun _ => Iff.rfl) (O.vanishesOn_mono (fun x hx => (hV x).resolve_right hx) hK)
  have hK' : O.vanishesOn W (toSchemeHom j ⁻¹ᵁ V) K' := (O.vanishesOn_pull j hK).of_iso
    ((O.pull _).mapIso ((O.pull j).mapIso e ≪≫ (asIso (O.openAdj j).counit).app K').symm)
  refine (Function.Bijective.of_comp_iff _ ((O.pushFullyFaithful_of_isClosedImmersion j).homEquiv
    (X := K') (Y := G) |>.trans e.symm.homFromEquiv).bijective).1 ?_
  convert (e.symm.homFromEquiv.bijective.comp (adj.homEquiv K' M).symm.bijective).comp
    (c.symm.homToEquiv.bijective.comp (hε K' hK')) using 1
  funext a
  simp [Iso.homFromEquiv, Iso.homToEquiv, Functor.FullyFaithful.homEquiv,
    adj.homEquiv_naturality_left_symm]

include hV in
/-- **Classes read on `X` may be read on an open and closed part that carries the supports.** -/
theorem ReadsClasses.of_clopen {E : Type*} [Add E] {n : ℕ} {reaches : E → ∀ q r, n + q = r → Prop}
    {QX : H X} {QW T : H W} (eQ : (O.pull j).obj QX ≅ QW)
    (h : ReadsClasses (O.vanishesOn X V) QX n reaches ((O.push j).obj T)) :
    ReadsClasses (O.vanishesOn W (toSchemeHom j ⁻¹ᵁ V)) QW n reaches T := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨θ.trans (openPartEquiv O j eQ T), fun v q r h G ε hG hε => ?_⟩
  obtain ⟨ε', hε'⟩ := exists_push_part O j hV
    (((O.pull j).commShiftIso (r : ℤ)).app QX ≪≫ (shiftFunctor _ (r : ℤ)).mapIso eQ) hε
  refine (hθ v q r h _ ε' (O.vanishesOn_push j hG) hε').trans ?_
  rw [← EquivLike.surjective_comp
      ((O.pushFullyFaithful_of_isClosedImmersion j).homEquiv (X := T) (Y := G)),
    ← EquivLike.comp_surjective _ (openPartEquiv O j eQ G)]
  exact iff_of_eq (congrArg Function.Surjective
    (funext fun b => openPartEquiv_comp O j eQ (θ v) b))

end Clopen

/-- **Reaching passes along `f`**: classes downstairs are classes upstairs, and one reaches every
class with supports as soon as the class upstairs does. -/
theorem exists_addEquiv_reaches_of_integratesOnto (f : X ⟶ Y) {V : X.obj.left.Opens}
    {U : Y.obj.left.Opens} {d p : ℕ} {QX : H X} {QY : H Y} {M : H X}
    (eS : (O.star f).obj QY ≅ QX⟦-(d : ℤ)⟧) (eP : (O.pull f).obj QY ≅ QX⟦(d : ℤ)⟧)
    {EX EY : Type*} [Add EX] [Add EY] {reachesX : EX → ∀ q r, p + d + q = r → Prop}
    {reachesY : EY → ∀ q r, p + q = r → Prop}
    (hX : ReadsClasses (O.vanishesOn X V) QX (p + d) reachesX (M⟦(d : ℤ)⟧))
    (hY : ReadsClasses (O.vanishesOn Y U) QY p reachesY ((O.push f).obj M))
    (hI : ∀ r : ℕ, IntegratesOnto O f V U QY r) :
    ∃ Φ : EY ≃+ EX, ∀ w, (∀ q r h, reachesX (Φ w) q r h) → ∀ q r h, reachesY w q r h := by
  obtain ⟨θX, hθX⟩ := hX
  obtain ⟨θY, hθY⟩ := hY
  have := (O.starAdj f).left_adjoint_additive
  let ψ : (QY ⟶ (O.push f).obj M) ≃+ (QX ⟶ M⟦(d : ℤ)⟧) :=
    { adjunctEquiv (O.starAdj f) (shiftAdj (H X) d) eS M with
      map_add' := adjunctEquiv_add (O.starAdj f) (shiftAdj (H X) d) eS }
  refine ⟨θY.trans (ψ.trans θX.symm), fun w hw q r h => ?_⟩
  obtain ⟨G, ε, F, δ, t, hG, hε, hF, hδ, ht⟩ := hI r
  refine (hθY w q r h G ε hG hε).2 (surjective_comp_of_surjective_map (O.push f) t (θY w)
    (surjective_comp_map_of_adjunct (O.starAdj f) (shiftAdj (H X) d) eS (θY w) ?_) ht)
  have hx := (hθX _ (q + d) (r + 2 * d) (by omega) _ _ (vanishesOn_shift O F d hF)
    (bijective_comp_pullShiftIso O f eP (vanishesOn_shift O) (by push_cast; ring) hδ)).1
      (hw _ _ (by omega))
  have hψ : θX ((θY.trans (ψ.trans θX.symm)) w) =
      adjunctEquiv (O.starAdj f) (shiftAdj (H X) d) eS M (θY w) := θX.apply_symm_apply _
  rwa [hψ] at hx

/-- **Reaching passes along `f`** smooth on an open and closed part that carries the object. -/
theorem exists_addEquiv_reaches_of_clopen [IsAlgClosed k] (W : X.obj.left.Opens)
    (hW : IsClosed (W : Set X.obj.left)) (f : X ⟶ Y) {V : X.obj.left.Opens}
    (hV : ∀ x, x ∈ V ∨ x ∈ W) {U : Y.obj.left.Opens} {d p : ℕ} {QX : H X} {QY : H Y}
    {QW : H (restrictOpen X W)} {M : H X} (hM : O.vanishesOn X V M)
    (eQ : (O.pull (openInclusion X W)).obj QX ≅ QW)
    (eS : (O.star (openInclusion X W ≫ f)).obj QY ≅ QW⟦-(d : ℤ)⟧)
    (eP : (O.pull (openInclusion X W ≫ f)).obj QY ≅ QW⟦(d : ℤ)⟧)
    {EX EY : Type*} [Add EX] [Add EY] {reachesX : EX → ∀ q r, p + d + q = r → Prop}
    {reachesY : EY → ∀ q r, p + q = r → Prop}
    (hX : ReadsClasses (O.vanishesOn X V) QX (p + d) reachesX (M⟦(d : ℤ)⟧))
    (hY : ReadsClasses (O.vanishesOn Y U) QY p reachesY ((O.push f).obj M))
    (hI : ∀ r : ℕ, IntegratesOnto O (openInclusion X W ≫ f)
      (toSchemeHom (openInclusion X W) ⁻¹ᵁ V) U QY r) :
    ∃ Φ : EY ≃+ EX, ∀ w, (∀ q r h, reachesX (Φ w) q r h) → ∀ q r h, reachesY w q r h := by
  have hrange : Set.range (toSchemeHom (openInclusion X W)) = W := W.range_ι
  have : IsClosedImmersion (toSchemeHom (openInclusion X W)) :=
    IsClosedImmersion.of_isPreimmersion _ (hrange ▸ hW)
  have := O.isIso_unit_app_of_vanishesOn hV hM
  let e : M ≅ (O.push (openInclusion X W)).obj ((O.pull (openInclusion X W)).obj M) :=
    asIso ((O.openAdj (openInclusion X W)).unit.app M)
  exact exists_addEquiv_reaches_of_integratesOnto O _ eS eP
    ((hX.of_iso ((shiftFunctor _ (d : ℤ)).mapIso e ≪≫
        (((O.push (openInclusion X W)).commShiftIso (d : ℤ)).app _).symm)).of_clopen O
      (openInclusion X W) (fun x => (hV x).imp_right fun h => hrange.ge h) eQ)
    (hY.of_iso ((O.push f).mapIso e ≪≫ (O.pushComp (openInclusion X W) f).some.app _)) hI

end SatakePackage.SatakeTheory
