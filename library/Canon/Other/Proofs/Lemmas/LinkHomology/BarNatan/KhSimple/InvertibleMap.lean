import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Primitive
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.TrivialPairs
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.RenumberingMap

/-!
# Invertible and primitive maps of a degree

A homogeneous map is invertible when it has a homogeneous inverse up to homotopy, and primitive
when no number but a sign divides it up to homotopy. Invertible maps compose, invertible maps
before or after a primitive one leave it primitive, and a primitive map generates wherever some
map generates. So a composite of equivalences with one primitive map among them is the generator
of a piece of surface with one critical point, and one of equivalences alone that of an isotopy.

## Main definitions

* `Canon.BarNatan.IsInvertibleMap`, `Canon.BarNatan.IsPrimitiveMap`.

## Main results

* `Canon.BarNatan.IsPrimitiveMap.comp_isInvertibleMap`,
  `Canon.BarNatan.IsInvertibleMap.comp_isPrimitiveMap`;
* `Canon.VirtualTangleDiagram.MoveEquiv.isInvertibleMap_of_isDegreeGenerator`;
* `Canon.BarNatan.Cut.isInvertibleMap_map_slot`, `Canon.BarNatan.Cut.isPrimitiveMap_map_slot`.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UndottedCob

variable {n : ℕ} {K L M : CochainComplex (Mat_ (UndottedCob ℤ n)) ℤ} {d e : ℤ}

/-- A map of degree `d` with an inverse of degree `-d` up to homotopy. -/
structure IsInvertibleMap (d : ℤ) (f : K ⟶ L) : Prop where
  /-- It has that degree. -/
  isHomogeneous : IsHomogeneousMap d f
  /-- It has an inverse of the opposite degree. -/
  exists_inverse : ∃ g : L ⟶ K, IsHomogeneousMap (-d) g ∧
    Nonempty (Homotopy (f ≫ g) (𝟙 K)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 L))

/-- A map of degree `d` that up to homotopy is divisible by signs alone. -/
structure IsPrimitiveMap (d : ℤ) (f : K ⟶ L) : Prop where
  /-- It has that degree. -/
  isHomogeneous : IsHomogeneousMap d f
  /-- Only a sign divides it. -/
  eq_one_or_neg_one : ∀ (c : ℤ) (x : K ⟶ L), Nonempty (Homotopy f (c • x)) → c = 1 ∨ c = -1

/-- Homotopy equivalences by homogeneous maps are invertible. -/
theorem isInvertibleMap_of_homotopyEquiv (u : HomotopyEquiv K L) (h : IsHomogeneousMap d u.hom)
    (h' : IsHomogeneousMap (-d) u.inv) : IsInvertibleMap d u.hom :=
  ⟨h, u.inv, h', ⟨u.homotopyHomInvId⟩, ⟨u.homotopyInvHomId⟩⟩

/-- The identity between equal complexes is invertible of degree zero. -/
theorem isInvertibleMap_eqToHom (h : K = L) : IsInvertibleMap 0 (eqToHom h) := by
  subst h
  exact isInvertibleMap_of_homotopyEquiv (HomotopyEquiv.refl K) (isHomogeneousMap_id K)
    (by simpa [HomotopyEquiv.refl] using isHomogeneousMap_id K)

namespace IsInvertibleMap

variable {f : K ⟶ L} {g : L ⟶ M}

/-- An invertible map, as a homotopy equivalence. -/
theorem exists_homotopyEquiv (h : IsInvertibleMap d f) :
    ∃ u : HomotopyEquiv K L, u.hom = f ∧ IsHomogeneousMap (-d) u.inv :=
  let ⟨g, hg, ⟨h₁⟩, ⟨h₂⟩⟩ := h.exists_inverse
  ⟨⟨f, g, h₁, h₂⟩, rfl, hg⟩

/-- Invertible maps compose. -/
theorem comp (hf : IsInvertibleMap d f) (hg : IsInvertibleMap e g) :
    IsInvertibleMap (d + e) (f ≫ g) := by
  obtain ⟨u, rfl, hu⟩ := hf.exists_homotopyEquiv
  obtain ⟨v, rfl, hv⟩ := hg.exists_homotopyEquiv
  refine isInvertibleMap_of_homotopyEquiv (u.trans v)
    (hf.isHomogeneous.comp hg.isHomogeneous) ?_
  rw [neg_add_rev]
  exact hv.comp hu

/-- A map homotopic to an invertible one up to sign is invertible. -/
theorem congr (hf : IsInvertibleMap d f) {f' : K ⟶ L} (h : IsHomogeneousMap d f')
    (hh : Nonempty (Homotopy f' f) ∨ Nonempty (Homotopy f' (-f))) : IsInvertibleMap d f' := by
  obtain ⟨g, hg, ⟨h₁⟩, ⟨h₂⟩⟩ := hf.exists_inverse
  obtain h' | h' := hh <;> obtain ⟨hh⟩ := h'
  · exact ⟨h, g, hg, ⟨(hh.compRight g).trans h₁⟩, ⟨(hh.compLeft g).trans h₂⟩⟩
  · exact ⟨h, (-1 : ℤ) • g, hg.zsmul _,
      ⟨(hh.compRight _).trans ((Homotopy.ofEq (by simp)).trans h₁)⟩,
      ⟨(hh.compLeft _).trans ((Homotopy.ofEq (by simp)).trans h₂)⟩⟩

end IsInvertibleMap

namespace IsPrimitiveMap

variable {f : K ⟶ L} {g : L ⟶ M}

/-- An invertible map after a primitive one leaves it primitive. -/
theorem comp_isInvertibleMap (hf : IsPrimitiveMap d f) (hg : IsInvertibleMap e g) :
    IsPrimitiveMap (d + e) (f ≫ g) := by
  refine ⟨hf.isHomogeneous.comp hg.isHomogeneous, fun c x ⟨h⟩ => ?_⟩
  obtain ⟨g', -, ⟨h₁⟩, -⟩ := hg.exists_inverse
  refine hf.eq_one_or_neg_one c (x ≫ g') ⟨?_⟩
  exact (Homotopy.ofEq (Category.comp_id f).symm).trans ((h₁.symm.compLeft f).trans
    ((Homotopy.ofEq (Category.assoc _ _ _).symm).trans ((h.compRight g').trans
      (Homotopy.ofEq (Preadditive.zsmul_comp _ _ _)))))

end IsPrimitiveMap

/-- An invertible map before a primitive one leaves it primitive. -/
theorem IsInvertibleMap.comp_isPrimitiveMap {f : K ⟶ L} {g : L ⟶ M} (hf : IsInvertibleMap d f)
    (hg : IsPrimitiveMap e g) : IsPrimitiveMap (d + e) (f ≫ g) := by
  refine ⟨hf.isHomogeneous.comp hg.isHomogeneous, fun c x ⟨h⟩ => ?_⟩
  obtain ⟨f', -, -, ⟨h₂⟩⟩ := hf.exists_inverse
  refine hg.eq_one_or_neg_one c (f' ≫ x) ⟨?_⟩
  exact (Homotopy.ofEq (Category.id_comp g).symm).trans ((h₂.symm.compRight g).trans
    ((Homotopy.ofEq (Category.assoc _ _ _)).trans ((h.compLeft f').trans
      (Homotopy.ofEq (Preadditive.comp_zsmul _ _ _)))))

/-- A primitive map generates where some map of its degree does. -/
theorem IsPrimitiveMap.isDegreeGenerator {f g : K ⟶ L} (hf : IsPrimitiveMap d f)
    (hg : IsDegreeGenerator d g) : IsDegreeGenerator d f :=
  hg.of_primitive hf.isHomogeneous hf.eq_one_or_neg_one

/-- A map homotopic to a generator up to sign generates. -/
theorem IsDegreeGenerator.congr {f g : K ⟶ L} (hf : IsDegreeGenerator d f)
    (hg : IsHomogeneousMap d g)
    (h : Nonempty (Homotopy g f) ∨ Nonempty (Homotopy g (-f))) : IsDegreeGenerator d g := by
  obtain ⟨s, hs, ⟨hgs⟩⟩ : ∃ s : ℤ, s * s = 1 ∧ Nonempty (Homotopy g (s • f)) :=
    h.elim (fun ⟨e⟩ => ⟨1, rfl, ⟨e.trans (Homotopy.ofEq (one_smul ℤ f).symm)⟩⟩)
      fun ⟨e⟩ => ⟨-1, rfl, ⟨e.trans (Homotopy.ofEq (neg_one_smul ℤ f).symm)⟩⟩
  refine ⟨hg, fun x hx => ?_, fun c ⟨hc⟩ => ?_⟩
  · obtain ⟨a, ⟨ha⟩⟩ := hf.exists_zsmul x hx
    refine ⟨a * s, ⟨ha.trans ?_⟩⟩
    exact (Homotopy.ofEq (show a • f = (a * s) • (s • f) by
      rw [smul_smul, mul_assoc, hs, mul_one])).trans ((hgs.smul (a * s)).symm)
  · have := hf.eq_zero_of_homotopy (c * s)
      ⟨(Homotopy.ofEq (mul_smul c s f)).trans ((hgs.smul c).symm.trans hc)⟩
    calc c = c * s * s := by rw [mul_assoc, hs, mul_one]
      _ = 0 := by rw [this, zero_mul]

/-- Where the maps of degree zero of a complex to itself have a generator, the identity is one. -/
theorem IsDegreeGenerator.id_of_endo {f : K ⟶ K} (hf : IsDegreeGenerator 0 f) :
    IsDegreeGenerator 0 (𝟙 K) := by
  refine hf.congr (isHomogeneousMap_id K) ?_
  obtain ⟨c, ⟨hc⟩⟩ := hf.exists_zsmul _ (isHomogeneousMap_id K)
  obtain ⟨a, ⟨ha⟩⟩ := hf.exists_zsmul (f ≫ f)
    (by simpa using hf.isHomogeneous.comp hf.isHomogeneous)
  have key : Homotopy f ((c * a) • f) :=
    (Homotopy.ofEq (Category.id_comp f).symm).trans ((hc.compRight f).trans
      ((Homotopy.ofEq (Preadditive.zsmul_comp _ _ _)).trans
        ((ha.smul c).trans (Homotopy.ofEq (mul_smul c a f).symm))))
  have h0 : c * a - 1 = 0 := hf.eq_zero_of_homotopy _
    ⟨(Homotopy.ofEq (by rw [sub_smul, one_smul])).trans (Homotopy.equivSubZero key.symm)⟩
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (show c * a = 1 by omega) with rfl | rfl
  · exact .inl ⟨hc.trans (Homotopy.ofEq (one_smul _ _))⟩
  · exact .inr ⟨hc.trans (Homotopy.ofEq (neg_one_smul _ _))⟩

/-- A generator of a degree in which some map is invertible is invertible, the maps of degree
zero of its source to itself being multiples of the identity. -/
theorem IsDegreeGenerator.isInvertibleMap {f u : K ⟶ L} (hf : IsDegreeGenerator d f)
    (hu : IsInvertibleMap d u) (hK : IsDegreeGenerator 0 (𝟙 K)) : IsInvertibleMap d f := by
  obtain ⟨v, rfl, hv⟩ := hu.exists_homotopyEquiv
  exact hu.congr hf.isHomogeneous
    (hf.homotopic_or_homotopic_neg (hK.homotopyEquiv v hu.isHomogeneous hv))

/-- Where the maps of a degree have a generator and one of them is invertible, the identity
generates the maps of degree zero of the source. -/
theorem IsDegreeGenerator.id_of_isInvertibleMap {f u : K ⟶ L} (hf : IsDegreeGenerator d f)
    (hu : IsInvertibleMap d u) : IsDegreeGenerator 0 (𝟙 K) := by
  obtain ⟨v, rfl, hv⟩ := hu.exists_homotopyEquiv
  refine IsDegreeGenerator.id_of_endo (f := f ≫ v.inv) ?_
  simpa [HomotopyEquiv.refl] using hf.of_homotopyEquiv (HomotopyEquiv.refl K) (a := 0)
    (isHomogeneousMap_id K) (by simpa using isHomogeneousMap_id K) v.symm hv
    (by rw [neg_neg]; exact hu.isHomogeneous)

/-- An invertible map generates the maps of its degree where some map does. -/
theorem IsInvertibleMap.isDegreeGenerator {f g : K ⟶ L} (hf : IsInvertibleMap d f)
    (hg : IsDegreeGenerator d g) : IsDegreeGenerator d f := by
  have hid := hg.id_of_isInvertibleMap hf
  obtain ⟨u, rfl, hu⟩ := hf.exists_homotopyEquiv
  exact hid.homotopyEquiv u hf.isHomogeneous hu

end Canon.BarNatan

namespace Canon.VirtualTangleDiagram

open BarNatan CategoryTheory

variable {b : ℕ} {D D' : VirtualTangleDiagram b}

/-- Between codes joined by moves every generator of the degree of the change of the signs is
invertible. -/
theorem MoveEquiv.isInvertibleMap_of_isDegreeGenerator (h : D.MoveEquiv D') {hD : D.IsPlanar}
    {hD' : D'.IsPlanar} {f : D.bracket ℤ hD ⟶ D'.bracket ℤ hD'}
    (hf : IsDegreeGenerator (D.signSum - D'.signSum) f) :
    IsInvertibleMap (D.signSum - D'.signSum) f := by
  obtain ⟨u, hu, hu'⟩ := (h.bracketEquivalentBySigns (k := ℤ)).2 hD hD'
  have hinv := isInvertibleMap_of_homotopyEquiv u hu (by rwa [neg_sub])
  exact hf.isInvertibleMap hinv (hf.id_of_isInvertibleMap hinv)

/-- Renumbering maps are invertible of degree zero. -/
theorem IsRenumberingMap.isInvertibleMap {hD : D.IsPlanar} {hD' : D'.IsPlanar}
    {f : D.bracket ℤ hD ⟶ D'.bracket ℤ hD'} (hf : IsRenumberingMap f) : IsInvertibleMap 0 f := by
  obtain ⟨g, rfl, h, h'⟩ := hf.exists_iso
  exact isInvertibleMap_of_homotopyEquiv (HomotopyEquiv.ofIso g) h (by rw [neg_zero]; exact h')

end Canon.VirtualTangleDiagram

namespace Canon.BarNatan.Cut

open CategoryTheory VirtualTangleDiagram

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
  {T T' : ∀ i, VirtualTangleDiagram (k i)} {D D' : VirtualTangleDiagram l}
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  (c : Cut A T D) (c' : Cut A T' D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- An invertible map in one piece gives an invertible map of cut diagrams. -/
theorem isInvertibleMap_map_slot {i₀ : Fin d} (hsame : ∀ i, i ≠ i₀ → T i = T' i) {e : ℤ}
    {f : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀)} (hf : IsInvertibleMap e f) :
    IsInvertibleMap e (c.map c' hD hD' (slotFamily (hT := hT) (hT' := hT') i₀ f)) := by
  obtain ⟨u, rfl, hu⟩ := hf.exists_homotopyEquiv
  exact ⟨c.isHomogeneousMap_map_slot c' hD hD' hf.isHomogeneous,
    c'.map c hD' hD (slotFamily i₀ u.inv), c'.isHomogeneousMap_map_slot c hD' hD hu,
    c'.nonempty_homotopy_map_slot_inv c hD' hD (fun i hi => (hsame i hi).symm) u.symm,
    c.nonempty_homotopy_map_slot_inv c' hD hD' hsame u⟩

/-- A generator of the degree of discs in a crossingless piece of a directed cut is primitive,
with identities at the other pieces. -/
theorem isPrimitiveMap_map_slot {t : Fin l → Bool}
    (hdir : A.IsDirected (fun i => (T i).isInward) t) {i₀ : Fin d}
    (hsame : ∀ i, i ≠ i₀ → T i = T' i) [IsEmpty (Fin (T i₀).numCrossings)]
    [IsEmpty (Fin (T' i₀).numCrossings)] (hin : (T' i₀).isInward = (T i₀).isInward)
    (φ : Cobordism (UnorientedVirtualTangleDiagram.stateSmoothing (hT i₀) (emptyLayer (T i₀)).1)
      (UnorientedVirtualTangleDiagram.stateSmoothing (hT' i₀) (emptyLayer (T' i₀)).1))
    (hφ : φ.IsDiscs) {g : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀)}
    (hg : IsDegreeGenerator φ.degree g) :
    IsPrimitiveMap φ.degree (c.map c' hD hD' (slotFamily (hT := hT) (hT' := hT') i₀ g)) := by
  refine ⟨c.isHomogeneousMap_map_slot c' hD hD' hg.isHomogeneous,
    fun e y ⟨h⟩ => c.eq_one_or_neg_one_of_homotopy_map c' hD hD' hdir (fun i => ?_) h⟩
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [slotFamily_self]
    exact hg.hasUnitColour hin φ hφ
  · rw [slotFamily_of_ne hi, sameMap, dif_pos (hsame i hi)]
    exact hasUnitColour_eqToHom (hsame i hi) _

end Canon.BarNatan.Cut

end
