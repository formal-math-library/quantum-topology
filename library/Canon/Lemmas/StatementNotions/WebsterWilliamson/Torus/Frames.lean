import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Point
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Puncture

/-!
# Frames of the universal line bundles

The group of a quotient stack is a split torus with given coordinates, and the coordinates in a
finite set have given values on the elements that relate two points. This holds for the classifying
stack of the torus and the empty set. If it holds for a set, then it holds for a bigger set and the
line bundle of a new coordinate without its zero section. For the set of all coordinates the
quotient stack is a point.

## Main definitions

* `WebsterWilliamson.QuotientStack.IsFrame`: the condition on the quotient stack.
* `WebsterWilliamson.QuotientStack.IsFrame.cocharacter`: the maps that the cocharacters define.

## Main results

* `WebsterWilliamson.QuotientStack.IsFrame.puncture`: a line bundle without its zero section.
* `WebsterWilliamson.QuotientStack.IsFrame.isPoint`: the case of all coordinates.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [CommRing k] {Q S T : QuotientStack k}

/-- The composite of a character with a map of quotient stacks. -/
def Character.pullback (χ : Character T) (φ : Map S T) : Character S where
  value A _ _ := (χ.value A).comp (φ.onGroup A)
  map_value f g := (χ.map_value f _).trans (congrArg (χ.value _) (φ.onGroup_mapGroup f g).symm)

variable {κ : Type} {χ : κ → Character S} {l : Finset κ}

variable (χ l) in
/-- The group is a split torus with the coordinates `χ`, and two points of the space are related by
the elements of the group for which the coordinates in `l` have given values. -/
structure IsFrame : Prop where
  bijective (A : Type) [CommRing A] [Algebra k A] :
    Function.Bijective (MonoidHom.pi fun s ↦ (χ s).value A)
  exists_smul_eq_iff {A : Type} [CommRing A] [Algebra k A] (x y : S.Points A) :
    ∃ t : κ → Aˣ, ∀ g : S.Group A, g • x = y ↔ ∀ s ∈ l, (χ s).value A g = t s

namespace IsFrame

variable (h : IsFrame χ l)

include h

theorem puncture [DecidableEq κ] {s : κ} (hs : s ∉ l) :
    IsFrame (fun t ↦ (χ t).pullback (χ s).projection) (insert s l) where
  bijective := h.bijective
  exists_smul_eq_iff {A} _ _ x y := by
    obtain ⟨x, u⟩ : S.Points A × Aˣ := x
    obtain ⟨y, v⟩ : S.Points A × Aˣ := y
    obtain ⟨t, ht⟩ := h.exists_smul_eq_iff x y
    refine ⟨Function.update t s (v * u⁻¹), fun (g : S.Group A) ↦ Prod.ext_iff.trans ?_⟩
    rw [Finset.forall_mem_insert, Function.update_self, eq_mul_inv_iff_mul_eq, and_comm]
    refine and_congr Iff.rfl ((ht g).trans (forall₂_congr fun t ht ↦ ?_))
    rw [Function.update_of_ne (ne_of_mem_of_not_mem ht hs)]
    rfl

variable {A : Type} [CommRing A] [Algebra k A]

theorem exists_smul_eq (x y : S.Points A) : ∃ g : S.Group A, g • x = y := by
  obtain ⟨t, ht⟩ := h.exists_smul_eq_iff x y
  obtain ⟨g, rfl⟩ := (h.bijective A).2 t
  exact ⟨g, (ht g).2 fun _ _ ↦ rfl⟩

theorem smul_eq_self {x : S.Points A} {g : S.Group A} (hg : ∀ s ∈ l, (χ s).value A g = 1) :
    g • x = x := by
  obtain ⟨t, ht⟩ := h.exists_smul_eq_iff x x
  refine (ht g).2 fun s hs ↦ (hg s hs).trans ?_
  rw [← (ht 1).1 (one_smul _ x) s hs, map_one]

/-- For the set of all coordinates, the quotient stack is a point. -/
theorem isPoint (hl : ∀ s, s ∈ l) (x₀ : S.Points k) : S.IsPoint := by
  refine fun A _ _ ↦ ⟨⟨mapPoint (Algebra.ofId k A) x₀⟩, fun x y ↦ ?_⟩
  obtain ⟨g, hg⟩ := h.exists_smul_eq x y
  obtain ⟨t, ht⟩ := h.exists_smul_eq_iff x y
  exact ⟨g, hg, fun g' hg' ↦ (h.bijective A).1 (funext fun s ↦
    ((ht g').1 hg' s (hl s)).trans ((ht g).1 hg s (hl s)).symm)⟩

/-- The points with values in a smooth algebra are smooth. -/
theorem isSmooth [Algebra.FormallySmooth k A] (x : S.Points A) : IsSmooth x := by
  intro B _ _ I hI y f g hg
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨f', rfl⟩ := Algebra.FormallySmooth.comp_surjective k A I hI f
  obtain ⟨t, ht⟩ := h.exists_smul_eq_iff (mapPoint f' x) y
  have key (s : κ) : ∃ u : Bˣ, Units.map (q : B →* B ⧸ I) u = (χ s).value _ g ∧
      (s ∈ l → u = t s) := by
    by_cases hs : s ∈ l
    · refine ⟨t s, ?_, fun _ ↦ rfl⟩
      obtain ⟨g₁, rfl⟩ := (h.bijective B).2 t
      have e : mapGroup q g₁ • mapPoint (q.comp f') x = mapPoint q y := by
        rw [mapPoint_comp, ← mapPoint_smul, (ht g₁).2 fun _ _ ↦ rfl]
      obtain ⟨t', ht'⟩ := h.exists_smul_eq_iff (mapPoint (q.comp f') x) (mapPoint q y)
      exact ((χ s).map_value q g₁).trans (((ht' _).1 e s hs).trans ((ht' g).1 hg s hs).symm)
    · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((χ s).value _ g : B ⧸ I)
      have hb' : IsUnit b := (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).1 (hb ▸ Units.isUnit _)
      exact ⟨hb'.unit, Units.ext hb, fun h ↦ (hs h).elim⟩
  choose u hu hu' using key
  obtain ⟨g', hg'⟩ := (h.bijective B).2 u
  refine ⟨f', g', rfl, (h.bijective _).1 (funext fun s ↦ ?_), (ht g').2 fun s hs ↦ ?_⟩
  · exact ((χ s).map_value q g').symm.trans ((congrArg _ (congrFun hg' s)).trans (hu s))
  · exact (congrFun hg' s).trans (hu' s hs)

/-- The smooth points have values in smooth algebras. -/
theorem formallySmooth (x₀ : S.Points k) {x : S.Points A} (hx : IsSmooth x) :
    Algebra.FormallySmooth k A :=
  .of_comp_surjective fun B _ _ I hI f ↦ by
    obtain ⟨g, hg⟩ := h.exists_smul_eq (mapPoint f x)
      (mapPoint (Ideal.Quotient.mkₐ k I) (mapPoint (Algebra.ofId k B) x₀))
    obtain ⟨f', -, hf', -⟩ := hx B I hI _ f g hg
    exact ⟨f', hf'⟩

/-- The map of the groups that a cocharacter defines. -/
def onGroup (θ : Character Q) (ψ : κ → ℤ) (A : Type) [CommRing A] [Algebra k A] :
    Q.Group A →* S.Group A :=
  (MulEquiv.ofBijective _ (h.bijective A)).symm.toMonoidHom.comp
    (MonoidHom.pi fun s ↦ (zpowGroupHom (ψ s)).comp (θ.value A))

theorem value_onGroup (θ : Character Q) (ψ : κ → ℤ) (g : Q.Group A) (s : κ) :
    (χ s).value A (h.onGroup θ ψ A g) = θ.value A g ^ ψ s :=
  congrFun ((MulEquiv.ofBijective _ (h.bijective A)).apply_symm_apply _) s

/-- The map that a cocharacter defines. -/
def cocharacter (x₀ : S.Points k) (θ : Character Q) (ψ : κ → ℤ) (hψ : ∀ s ∈ l, ψ s = 0) :
    Map Q S where
  onGroup := h.onGroup θ ψ
  onPoints {A} _ _ _ := mapPoint (Algebra.ofId k A) x₀
  onGroup_mapGroup {A B} _ _ _ _ f g := (h.bijective B).1 <| funext fun s ↦ by
    refine (h.value_onGroup θ ψ _ s).trans (.trans ?_ ((χ s).map_value f _))
    rw [value_onGroup, map_zpow, θ.map_value]
  onPoints_mapPoint f _ := (congrArg (mapPoint · x₀) (Subsingleton.elim _ _)).trans
    (mapPoint_comp f (Algebra.ofId k _) x₀)
  onPoints_smul _ _ := (h.smul_eq_self fun s hs ↦ by rw [value_onGroup, hψ s hs, zpow_zero]).symm

theorem isSmooth_cocharacter (hQ : ∀ {A : Type} [CommRing A] [Algebra k A] {x : Q.Points A},
    QuotientStack.IsSmooth x → Algebra.FormallySmooth k A) (x₀ : S.Points k) (θ : Character Q)
    {ψ : κ → ℤ} (hψ : ∀ s ∈ l, ψ s = 0) : (h.cocharacter x₀ θ ψ hψ).IsSmooth := fun hx ↦
  have := hQ hx
  h.isSmooth _

end IsFrame

end WebsterWilliamson.QuotientStack
