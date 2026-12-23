import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.FamilyFunctions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SingleLabel

/-!
# The functions of a degree at coinciding points

Let `W' ⟶ V × T` be an affine family over a product with a stack `T` with weights, the powers of an
invertible class `c`.  The functions of degree `m` near tuples of `m` points restrict, where all
points coincide, to the functions on `W'` of weight `c ^ m`, and the permutations of the points act
trivially there.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `MainEquivalence.IsDegreePart.coincide`: parts at coinciding points.
* `MainEquivalence.IsDegreePart.nearPoint`: parts near one point.
* `MainEquivalence.FunctionDegrees.exists_coincide`: the functions of a degree.
* `MainEquivalence.FunctionDegrees.map_move_eq`: permutations of coinciding points.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  AlgebraicGeometry InfinityCat

noncomputable section

namespace MainEquivalence

/-- Arrows that keep an arrow from a value of a functor keep its image in a square where their own
images are endomorphisms. -/
theorem map_comp_squareArrow_of_fixed {A A' A₀ A₀' : Type*} [Category* A] [Category* A']
    [Category* A₀] [Category* A₀'] {F : A ⥤ A'} {F₀ : A₀ ⥤ A₀'} {s : A ⥤ A₀} {t : A' ⥤ A₀'}
    {S : A ⥤ A} {S' : A' ⥤ A'} {O : A'} {O₀ : A₀'} {c : A} (e : F ⋙ t = s ⋙ F₀) (hO : t.obj O = O₀)
    (e' : F ⋙ S' = S ⋙ F) (hO' : S'.obj O = O) (h : S ⋙ s = s) (h' : S' ⋙ t = t)
    {w : F.obj c ⟶ O} {x : c ⟶ S.obj c} (hx : F.map x ≫ squareArrow e' hO' w = w) :
    F₀.map (s.map x ≫ eqToHom (Functor.congr_obj h c)) ≫ squareArrow e hO w =
      squareArrow e hO w := by
  have h₁ := squareArrow_comp e hO x (squareArrow e' hO' w)
  rw [hx, squareArrow_squareArrow e' hO' e hO h h' e hO] at h₁
  rw [Functor.map_comp, Category.assoc]
  exact h₁.symm

variable {k : Type u} [Field k] [CharZero k]

section Parts

variable {Y' Y D Y₀' Y₀ D₀ : Prestack k} {f : Y' ⟶ Y} {p : Y ⟶ D} {f₀ : Y₀' ⟶ Y₀} {p₀ : Y₀ ⟶ D₀}
  {t' : Y₀' ⟶ Y'} {t : Y₀ ⟶ Y} {s : D₀ ⟶ D} {c c' : qcohHo.obj (op Y)}
  {w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y'}
  {w' : (sheafPullback f).obj c' ⟶ Tori.unitSheaf Y'}

/-- Parts are kept by equivalences. -/
theorem IsDegreePart.pull_of_isEquivalence [(sheafPullback t').Full] [(sheafPullback t').Faithful]
    [(sheafPullback s).IsEquivalence] {ℓ : SheafClasses Y} (hw : IsDegreePart f p ℓ w)
    (sq : t' ≫ f = f₀ ≫ t) (sq' : t ≫ p = p₀ ≫ s) :
    IsDegreePart f₀ p₀ (pullbackClass t ℓ) (pullFunctions sq w) :=
  (hw.of_bijective sq sq' fun _ =>
    (Functor.FullyFaithful.ofFullyFaithful (sheafPullback t')).map_bijective _ _).of_isEquivalence

/-- **Parts of the functions of one class** are isomorphic. -/
theorem IsDegreePart.exists_iso [(sheafPullback p).Full] [(sheafPullback p).Faithful]
    {ℓ : (SheafClasses Y)ˣ} (hw : IsDegreePart f p (ℓ : SheafClasses Y) w)
    (hw' : IsDegreePart f p (ℓ : SheafClasses Y) w') :
    ∃ θ : c ≅ c', (sheafPullback f).map θ.hom ≫ w' = w := by
  have h {a b : qcohHo.obj (op Y)} {u : (sheafPullback f).obj a ⟶ Tori.unitSheaf Y'}
      {v : (sheafPullback f).obj b ⟶ Tori.unitSheaf Y'} (hu : IsDegreePart f p ↑ℓ u)
      (hv : IsDegreePart f p ↑ℓ v) : Function.Bijective fun x : a ⟶ b =>
        (sheafPullback f).map x ≫ v := by
    obtain ⟨M, i, -⟩ := hu
    exact hv.bijective ⟨M, ⟨i⟩⟩
  obtain ⟨x, hx⟩ := (h hw hw').2 w
  obtain ⟨y, hy⟩ := (h hw' hw).2 w'
  replace hx : (sheafPullback f).map x ≫ w' = w := hx
  replace hy : (sheafPullback f).map y ≫ w = w' := hy
  exact ⟨⟨x, y, (h hw hw).1 (by simp [hx, hy]), (h hw' hw').1 (by simp [hx, hy])⟩, hx⟩

/-- Arrows that keep the functions keep their images where they fix the points. -/
theorem map_comp_pullFunctions_of_fixed (sq : t' ≫ f = f₀ ≫ t) {σ' : Y' ⟶ Y'} {σ : Y ⟶ Y}
    (sσ : σ' ≫ f = f ≫ σ) {x : c ⟶ (sheafPullback σ).obj c}
    (hx : (sheafPullback f).map x ≫ pullFunctions sσ w = w) (h : t ≫ σ = t) (h' : t' ≫ σ' = t') :
    (sheafPullback f₀).map ((sheafPullback t).map x ≫
      eqToHom (Functor.congr_obj (sheafPullback_of_comp h) c)) ≫ pullFunctions sq w =
        pullFunctions sq w := by
  rw [pullFunctions_eq] at hx ⊢
  exact map_comp_squareArrow_of_fixed (sheafPullback_square sq) (sheafPullback_unitSheaf t')
    (sheafPullback_square sσ) (sheafPullback_unitSheaf σ') (sheafPullback_of_comp h)
    (sheafPullback_of_comp h') hx

/-- Endomorphisms of a part that keep the functions are identities. -/
theorem IsDegreePart.eq_id [(sheafPullback p).Full] [(sheafPullback p).Faithful]
    {ℓ : (SheafClasses Y)ˣ} (hw : IsDegreePart f p (ℓ : SheafClasses Y) w) {x : c ⟶ c}
    (hx : (sheafPullback f).map x ≫ w = w) : x = 𝟙 c := by
  obtain ⟨M, i, -⟩ := id hw
  exact (hw.bijective ⟨M, ⟨i⟩⟩).1 (by simpa using hx)

end Parts

section OnePoint

variable (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom] {W' V T : Prestack k}
  {ι κ : Type u} [Unique κ]

omit [CharZero k] [IsSeparated X.hom] in
/-- Permutations fix the tuples whose points coincide. -/
theorem spreadDiagonal_perm (B : Prestack k) (φ : ι → κ) (σ : Equiv.Perm ι) :
    spreadDiagonal X B φ ≫ spreadDiagonal X B σ = spreadDiagonal X B φ :=
  (spreadDiagonal_comp X B σ φ).symm.trans
    (congrArg (spreadDiagonal X B) (funext fun _ => Subsingleton.elim _ _))

omit [CharZero k] [IsSeparated X.hom] in
/-- Tuples with one entry are tuples of distinct points. -/
theorem isIso_distinctSpreadInclusion (B : Prestack k) : IsIso (distinctSpreadInclusion X B κ) :=
  isIso_subprestackMap (subprestack.preimage_closed distinctPoints_closed (spreadProj X B κ)) (by
    rw [show distinctPoints X κ = Set.univ from
      Set.eq_univ_of_forall fun _ _ _ _ => Function.injective_of_subsingleton _]
    rfl)

/-- Sheaves near one point are those on a product. -/
theorem isEquivalence_sheafPullback_entryValue {B : Prestack k} (hB : IsDerivedStack B.obj) :
    (sheafPullback (prod.lift (spreadProj X B κ) (entryValue X B default))).IsEquivalence := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have h := (isPointwiseEquivalence_entryValue X hB (κ := κ)).comp
    (isPointwiseEquivalence_of_isIso (prodSwap B (tuplesDeRham X κ)).hom)
  have e : prod.lift (entryValue X B (default : κ)) (spreadProj X B κ) ≫ (prodSwap B _).hom =
      prod.lift (spreadProj X B κ) (entryValue X B default) := by
    rw [prodSwap, comp_prodLift, prod.lift_snd, prod.lift_fst]
  rw [e] at h
  exact h.isEquivalence_qcohHo_map

/-- **Parts of the functions near one point** come from the values there. -/
theorem IsDegreePart.nearPoint {f : W' ⟶ prod V T} (ha : IsAffineMorphism (Hom.points f))
    (hW' : IsDerivedStack W'.obj) (hV : IsDerivedStack V.obj) (hT : IsPerfectArtinStack T)
    (ℓ : (SheafClasses (prod V T))ˣ) {c : qcohHo.obj (op (prod V T))}
    {w : (sheafPullback f).obj c ⟶ Tori.unitSheaf W'} (hw : IsDegreePart f (prod.fst V T) ℓ w) :
    IsDegreePart (spreadMap X f κ) (spreadMap X (prod.fst V T) κ)
      (pullbackClass (entryValue X (prod V T) default) ℓ)
      (pullFunctions (spreadMap_entryValue X f default).symm w) := by
  have := isEquivalence_sheafPullback_entryValue X (κ := κ) hW'
  have := isEquivalence_sheafPullback_entryValue X (κ := κ) hV
  have sq {A B : Prestack k} (g : A ⟶ B) :
      prod.lift (spreadProj X A κ) (entryValue X A default) ≫ prod.map (𝟙 _) g =
        spreadMap X g κ ≫ prod.lift (spreadProj X B κ) (entryValue X B default) := by
    rw [prod.lift_map, Category.comp_id, comp_prodLift, spreadMap_proj, spreadMap_entryValue]
  exact ((hw.times ha hT ℓ (tuplesDeRham X κ)).pull_of_isEquivalence (sq f) (sq _)).of_comp
    (prod.lift_snd _ _) (prod.lift_snd _ _) (spreadMap_entryValue X f default).symm

end OnePoint

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {W' V T : Prestack k} {G H : Type u} [CommRing G]
  [HopfAlgebra k G] [ConnectedSpace (PrimeSpectrum G)] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k G ⟶ (prod V T).obj}
  (hη : IsClassifyingStack k G η) (hG : HopfAlgebra.IsReductive k G)
  (hW : IsPerfectArtinStack (localSystems X (prod V T))) {η' : classifyingPoints k H ⟶ V.obj}
  (hη' : IsClassifyingStack k H η') (hH : HopfAlgebra.IsReductive k H)
  (hV : IsPerfectArtinStack (localSystems X V)) {f : W' ⟶ prod V T} {ι κ : Type u} [Finite ι]
  [Nonempty ι] [Unique κ]

include hη hG hW hη' hH hV in
/-- **Parts of the functions near tuples of points** restrict to parts at coinciding points. -/
theorem IsDegreePart.coincide (hf : IsAffineMorphism (Hom.points (spreadMap X f ι)))
    (hT : IsDerivedStack T.obj) (hT' : IsPerfectArtinStack T) (φ : ι → κ)
    (ℓ : (SheafClasses (spreadPrestack X (prod V T) ι))ˣ) {c : _}
    {w : (sheafPullback (spreadMap X f ι)).obj c ⟶ Tori.unitSheaf (spreadPrestack X W' ι)}
    (hw : IsDegreePart (spreadMap X f ι) (spreadMap X (prod.fst V T) ι)
      (ℓ : SheafClasses (spreadPrestack X (prod V T) ι)) w) :
    IsDegreePart (spreadMap X f κ) (spreadMap X (prod.fst V T) κ)
      (pullbackClass (spreadDiagonal X (prod V T) φ) ℓ)
      (pullFunctions (spreadDiagonal_spreadMap X f φ) w) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hi (B : Prestack k) : (sheafPullback (distinctSpreadInclusion X B κ)).IsEquivalence :=
    have := isIso_distinctSpreadInclusion X (κ := κ) B
    (isPointwiseEquivalence_of_isIso (distinctSpreadInclusion X B κ)).isEquivalence_qcohHo_map
  have := hi W'
  have := hi V
  have := hi (prod V T)
  have hφ : Function.Surjective φ := fun j => ⟨Classical.arbitrary ι, Subsingleton.elim _ _⟩
  have h := hw.stratum hη hG hW hη' hH hV hf hT hT' hφ (unit_mem_dualisableClasses ℓ)
  have sq := (distinctSpreadMap_inclusion X f κ).symm
  refine IsDegreePart.of_pull sq (distinctSpreadMap_inclusion X (prod.fst V T) κ).symm ?_
  rw [pullbackClass_pullbackClass, pullFunctions_pullFunctions (spreadDiagonal_spreadMap X f φ) sq
    rfl rfl (stratum_spreadMap X f φ)]
  exact h.of_iso (eqToIso (Functor.congr_obj (sheafPullback_of_comp rfl) c))

section Degrees

variable {c : (SheafClasses T)ˣ} {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}
  (d : FunctionDegrees c β) (hW' : IsDerivedStack W'.obj) (hT : IsDerivedStack T.obj)
  (hT' : IsPerfectArtinStack T) (hf : SSet.leftFibrations (Hom.points f))
  (ha : IsAffineMorphism (Hom.points f))
  (hc : HasWeights T fun n : ℤ => ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T)) (m : ℕ)
  (φ : ULift.{u} (Fin (m + 1)) → κ)

include hη hG hW hη' hH hV hT hT' hf ha in
/-- At coinciding points the functions of a degree are a part of the functions. -/
theorem FunctionDegrees.isDegreePart_coincide :
    IsDegreePart (spreadMap X f κ) (spreadMap X (prod.fst V T) κ)
      (pullbackClass (entryValue X (prod V T) default) (pullbackClass (prod.snd V T)
        ((c ^ (m + 1) : (SheafClasses T)ˣ) : SheafClasses T)))
      (pullFunctions (spreadDiagonal_spreadMap X f φ) (d.function m)) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := exists_units_spreadClass X fun _ : ULift.{u} (Fin (m + 1)) =>
    Units.map (pullbackClass (prod.snd V T)) c
  have h := d.isDegreePart m
  simp only [Units.coe_map] at hℓ
  rw [← hℓ] at h
  have h' := h.coincide hη hG hW hη' hH hV (isAffineMorphism_spreadMap X hf ha _) hT hT' φ
  rw [hℓ, pullbackClass_spreadDiagonal_spreadClass, spreadClass, Fintype.prod_unique] at h'
  simpa [Subsingleton.elim (φ _) default] using h'

include hη hG hW hη' hH hV hW' hT hT' hf ha hc in
/-- **The functions of a degree at coinciding points** are the functions of a weight at the point.
-/
theorem FunctionDegrees.exists_coincide {A : qcohHo.obj (op (prod V T))}
    {w : (sheafPullback f).obj A ⟶ Tori.unitSheaf W'}
    (hw : IsDegreePart f (prod.fst V T) (pullbackClass (prod.snd V T)
      ((c ^ (m + 1) : (SheafClasses T)ˣ) : SheafClasses T)) w) :
    ∃ θ : (sheafPullback (entryValue X (prod V T) default)).obj A ≅
        (sheafPullback (spreadDiagonal X (prod V T) φ)).obj (d.sheaf m).obj,
      (sheafPullback (spreadMap X f κ)).map θ.hom ≫
        pullFunctions (spreadDiagonal_spreadMap X f φ) (d.function m) =
          pullFunctions (spreadMap_entryValue X f default).symm w := by
  obtain ⟨_, _⟩ := full_and_faithful_spreadMap (ι := κ) hη hG hW hη' hH hV hT hc (l₀ := 0) (by simp)
  have h := d.isDegreePart_coincide hη hG hW hη' hH hV hT hT' hf ha m φ
  let ℓ := Units.map (pullbackClass (prod.snd V T)) (c ^ (m + 1))
  exact (IsDegreePart.nearPoint X (κ := κ) ha hW' hη'.2.1 hT' ℓ hw).exists_iso
    (ℓ := Units.map (pullbackClass (entryValue X (prod V T) default)) ℓ) h

include hη hG hW hη' hH hV hT hT' hf ha hc in
/-- **Permutations of coinciding points** act trivially on the functions of a degree. -/
theorem FunctionDegrees.map_move_eq (σ : Equiv.Perm (ULift.{u} (Fin (m + 1)))) (h : _) :
    (sheafPullback (spreadDiagonal X (prod V T) φ)).map ((d.sheaf m).move σ).hom = eqToHom h := by
  obtain ⟨_, _⟩ := full_and_faithful_spreadMap (ι := κ) hη hG hW hη' hH hV hT hc (l₀ := 0) (by simp)
  have h₁ := IsDegreePart.eq_id (ℓ := Units.map (pullbackClass (entryValue X (prod V T) default))
    (Units.map (pullbackClass (prod.snd V T)) (c ^ (m + 1))))
      (d.isDegreePart_coincide hη hG hW hη' hH hV hT hT' hf ha m φ)
      (map_comp_pullFunctions_of_fixed (spreadDiagonal_spreadMap X f φ)
        (spreadDiagonal_spreadMap X f σ) (d.move_function m σ) (spreadDiagonal_perm X _ φ σ)
        (spreadDiagonal_perm X _ φ σ))
  exact ((comp_eqToHom_iff _ _ _).1 h₁).trans (Category.id_comp _)

end Degrees

end MainEquivalence
