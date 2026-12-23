import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Gluing

/-!
# Counting classes through a sub-gluing

When a gluing contains gluings made beforehand, its closed classes are those of the contracted
gluing and the classes that were closed before.
-/

namespace Canon.Gluing

open Function Relation

variable {V W X R U : Type*}

/-- The relation on `V` made by carrying `s` along `f`. -/
def imageSetoid (f : W → V) (s : Setoid W) : Setoid V :=
  EqvGen.setoid fun x y => ∃ w w', s w w' ∧ f w = x ∧ f w' = y

theorem imageSetoid_of_rel (f : W → V) {s : Setoid W} {w w' : W} (h : s w w') :
    imageSetoid f s (f w) (f w') :=
  .rel _ _ ⟨w, w', h, rfl, rfl⟩

/-- A carried relation holds only between equal points and images of related points. -/
theorem imageSetoid_cases {f : W → V} (hf : Injective f) {s : Setoid W} {x y : V}
    (h : imageSetoid f s x y) : x = y ∨ ∃ w w', s w w' ∧ f w = x ∧ f w' = y := by
  induction h with
  | rel x y h => exact .inr h
  | refl x => exact .inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | ⟨w, w', h, rfl, rfl⟩
    exacts [.inl rfl, .inr ⟨w', w, s.symm' h, rfl, rfl⟩]
  | trans x y z _ _ ih ih' =>
    rcases ih with rfl | ⟨w, w', h, rfl, rfl⟩
    · exact ih'
    · rcases ih' with rfl | ⟨u, u', h', e, rfl⟩
      · exact .inr ⟨w, w', h, rfl, rfl⟩
      · obtain rfl := hf e
        exact .inr ⟨w, u', s.trans' h h', rfl, rfl⟩

/-- Counting form of contraction for a relation `T` made of `a` and of the image of `s`. -/
theorem card_contract_image [Finite V] [Finite W] {ι : W → V} (hι : Injective ι) (j : U → W)
    {a T : Setoid V} {s : Setoid W} (ha : a ≤ T) (hs : ∀ w w', s w w' → T (ι w) (ι w'))
    (hT : T ≤ a ⊔ imageSetoid ι s) (has : ∀ w w', a (ι w) (ι w') → s w w') :
    Nat.card {c : Quotient T // ∀ u, Quotient.mk _ (ι (j u)) ≠ c} =
      Nat.card {c : Quotient s // ∀ u, Quotient.mk _ (j u) ≠ c} +
        Nat.card {c : Quotient a // ∀ w, Quotient.mk a (ι w) ≠ c} := by
  have him : imageSetoid ι s ≤ T := Setoid.eqvGen_le fun x y ⟨w, w', h, hx, hy⟩ =>
    hx ▸ hy ▸ hs w w' h
  have hT' : a ⊔ imageSetoid ι s = T := le_antisymm (sup_le ha him) hT
  have hs' : a.comap ι ⊔ (imageSetoid ι s).comap ι = s := by
    refine le_antisymm (sup_le (fun w w' h => has w w' h) fun w w' h => ?_) fun w w' h =>
      (le_sup_right : (imageSetoid ι s).comap ι ≤ _) (imageSetoid_of_rel ι h)
    rcases imageSetoid_cases hι h with e | ⟨u, u', hu, e, e'⟩
    · rw [hι e]
    · rwa [← hι e, ← hι e']
  have := card_contract ι j a (imageSetoid ι s) fun x y h hxy => by
    rcases imageSetoid_cases hι h with e | ⟨u, u', -, e, e'⟩
    exacts [absurd e hxy, ⟨⟨u, e⟩, ⟨u', e'⟩⟩]
  rwa [hT', hs'] at this

/-- The classes of a carried relation that miss `ι` are the classes upstairs that miss `j`, when
`ι` covers what the carrying map misses and meets its image exactly in that of `j`. -/
theorem card_imageSetoid {u : X → V} (hu : Injective u) (t : Setoid X) {ι : W → V} {j : R → X}
    (hcov : ∀ v, v ∉ Set.range u → v ∈ Set.range ι) (hj : ∀ r, u (j r) ∈ Set.range ι)
    (hι : ∀ x w, ι w = u x → ∃ r, j r = x) :
    Nat.card {c : Quotient (imageSetoid u t) // ∀ w, Quotient.mk _ (ι w) ≠ c} =
      Nat.card {c : Quotient t // ∀ r, Quotient.mk t (j r) ≠ c} := by
  let F : Quotient t → Quotient (imageSetoid u t) :=
    Quotient.map' u fun _ _ h => imageSetoid_of_rel u h
  have hF : ∀ x y, imageSetoid u t (u x) (u y) → t x y := fun x y h => by
    rcases imageSetoid_cases hu h with e | ⟨w, w', hw, e, e'⟩
    · rw [hu e]
    · rwa [← hu e, ← hu e']
  refine (Nat.card_congr (Equiv.ofBijective
    (fun c : {c : Quotient t // ∀ r, Quotient.mk t (j r) ≠ c} =>
      (⟨F c.1, ?_⟩ : {c : Quotient (imageSetoid u t) // ∀ w, Quotient.mk _ (ι w) ≠ c}))
    ⟨?_, ?_⟩)).symm
  · obtain ⟨c, hc⟩ := c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    intro w h
    rcases imageSetoid_cases hu (Quotient.exact h) with e | ⟨y, y', hy, e, e'⟩
    · obtain ⟨r, hr⟩ := hι x w e
      exact hc r (congrArg _ hr)
    · obtain rfl := hu e'
      obtain ⟨r, hr⟩ := hι y w e.symm
      exact hc r (Quotient.sound (hr ▸ hy))
  · rintro ⟨c, hc⟩ ⟨c', hc'⟩ h
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c'
    exact Subtype.ext (Quotient.sound (hF x y (Quotient.exact (congrArg Subtype.val h))))
  · rintro ⟨c, hc⟩
    obtain ⟨v, rfl⟩ := Quotient.exists_rep c
    by_cases hv : v ∈ Set.range u
    · obtain ⟨x, rfl⟩ := hv
      refine ⟨⟨Quotient.mk t x, fun r h => ?_⟩, Subtype.ext rfl⟩
      obtain ⟨w, hw⟩ := hj r
      exact hc w (hw ▸ Quotient.sound (imageSetoid_of_rel u (Quotient.exact h)))
    · obtain ⟨w, hw⟩ := hcov v hv
      exact absurd (hw ▸ rfl) (hc w)

universe u₁ u₂ u₃

variable {ι : Type u₁} {F : ι → Type u₂} {P : ι → Type u₃}

/-- The disjoint union of relations. -/
def sigmaSetoid (s : ∀ i, Setoid (F i)) : Setoid (Σ i, F i) :=
  Setoid.ker fun x => (⟨x.1, Quotient.mk (s x.1) x.2⟩ : Σ i, Quotient (s i))

theorem sigmaSetoid_mk {s : ∀ i, Setoid (F i)} {i : ι} {x y : F i} :
    sigmaSetoid s ⟨i, x⟩ ⟨i, y⟩ ↔ s i x y :=
  ⟨fun h => Quotient.exact (eq_of_heq (Sigma.mk.inj h).2),
    fun h => congrArg (Sigma.mk i) (Quotient.sound h)⟩

theorem eq_fst_of_sigmaSetoid {s : ∀ i, Setoid (F i)} {x y : Σ i, F i}
    (h : sigmaSetoid s x y) : x.1 = y.1 :=
  congrArg (fun z : Σ i, Quotient (s i) => z.1) (Setoid.ker_def.1 h)

/-- The classes of a disjoint union of relations that miss a family are those of the summands. -/
theorem card_sigmaSetoid [Fintype ι] [∀ i, Finite (F i)] (s : ∀ i, Setoid (F i))
    (j : ∀ i, P i → F i) :
    Nat.card {c : Quotient (sigmaSetoid s) //
      ∀ r : Σ i, P i, Quotient.mk _ (⟨r.1, j r.1 r.2⟩ : Σ i, F i) ≠ c} =
      ∑ i, Nat.card {c : Quotient (s i) // ∀ r, Quotient.mk (s i) (j i r) ≠ c} := by
  rw [← Nat.card_sigma]
  have hsurj : Surjective fun x : Σ i, F i =>
      (⟨x.1, Quotient.mk (s x.1) x.2⟩ : Σ i, Quotient (s i)) := by
    rintro ⟨i, c⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact ⟨⟨i, x⟩, rfl⟩
  let e := Setoid.quotientKerEquivOfSurjective _ hsurj
  refine Nat.card_congr ((e.subtypeEquiv
    (q := fun z => ∀ r, Quotient.mk (s z.1) (j z.1 r) ≠ z.2) fun c => ?_).trans
    ⟨fun z => ⟨z.1.1, z.1.2, z.2⟩, fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩, fun _ => rfl, fun _ => rfl⟩)
  obtain ⟨⟨i, x⟩, rfl⟩ := Quotient.exists_rep c
  refine ⟨fun h r hr => h ⟨i, r⟩ (Quotient.sound (sigmaSetoid_mk.2 (Quotient.exact hr))),
    fun h ⟨i', r⟩ hr => ?_⟩
  obtain rfl := eq_fst_of_sigmaSetoid (Quotient.exact hr)
  exact h r (Quotient.sound (sigmaSetoid_mk.1 (Quotient.exact hr)))

end Canon.Gluing
