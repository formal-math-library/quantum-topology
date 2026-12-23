import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse
import Canon.AlgebraicTopology.Spectrum.IndexingSetEquivalence
import Canon.AlgebraicTopology.Spectrum.SpaceTensor
import Canon.AlgebraicTopology.Spectrum.Spectrification
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# Pairings of spectra

A pairing of prespectra `X` over `U` and `Y` over `U'` with values in `Z` over `U × U'` consists of
maps `X V × Y W → Z (V × W)` that are based in each variable, continuous on compact spaces and
compatible with the structure maps. A pairing `X × Y → S` of spectra is universal when every other
one factors uniquely through it, as for the external smash product `S = X ∧ Y`.

## Main definitions

* `CoordinateFree.ExternalPairing`: pairings.
* `CoordinateFree.ExternalPairing.IsUniversal`: universal pairings.

## Main results

* `CoordinateFree.ExternalPairing.IsUniversal.exists_comm`: `X ∧ Y` is `Y ∧ X`.
* `CoordinateFree.ExternalPairing.IsUniversal.exists_assoc`: `(X ∧ Y) ∧ W` is `X ∧ (Y ∧ W)`.
* `CoordinateFree.ExternalPairing.IsUniversal.existsUnique_unit`: maps out of the smash product of
  `Y` with the sphere spectrum.
* `CoordinateFree.ExternalPairing.IsUniversal.exists_unit`: the smash product of `Y` with the sphere
  spectrum over the zero space is `Y`.
-/

noncomputable section

namespace CoordinateFree

open CategoryTheory OnePoint Topology WithLp

universe u

open IndexingSet Prespectrum

variable {U U' U'' : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup U']
  [InnerProductSpace ℝ U'] [NormedAddCommGroup U''] [InnerProductSpace ℝ U'']

namespace ExternalPairing

/-! ### Levels -/

/-- Moving to an equal level. -/
abbrev move (X : Prespectrum.{u, u} (univ : IndexingSet U)) {V W : (univ : IndexingSet U)}
    (h : V.1 = W.1) (x : X.space V) : X.space W :=
  X.structureMap V W h.le (x, OnePoint.some 0)

theorem move_self (X : Prespectrum.{u, u} (univ : IndexingSet U)) {V : (univ : IndexingSet U)}
    (x : X.space V) : move X rfl x = x :=
  X.structureMap_self V x

theorem move_move (X : Prespectrum.{u, u} (univ : IndexingSet U)) {V W W' : (univ : IndexingSet U)}
    (h : V.1 = W.1) (h' : W.1 = W'.1) (x : X.space V) :
    move X h' (move X h x) = move X (h.trans h') x :=
  (X.structureMap_trans _ _ _ h.le h'.le x 0 0).trans <|
    congrArg (fun c => X.structureMap _ _ _ (x, OnePoint.some c)) (Subtype.ext (add_zero _))

theorem move_injective (X : Prespectrum.{u, u} (univ : IndexingSet U))
    {V W : (univ : IndexingSet U)} (h : V.1 = W.1) : Function.Injective (move X h) := by
  intro x y e
  have := congrArg (move X h.symm) e
  rwa [move_move, move_move, move_self, move_self] at this

theorem move_structureMap (X : Prespectrum.{u, u} (univ : IndexingSet U))
    {V W V' W' : (univ : IndexingSet U)} (hV : V.1 = V'.1) (hW : W.1 = W'.1) (h : V.1 ≤ W.1)
    (h' : V'.1 ≤ W'.1) (x : X.space V) (a : ↥(W.1 ⊓ V.1ᗮ)) (a' : ↥(W'.1 ⊓ V'.1ᗮ))
    (ha : a'.1 = a.1) :
    move X hW (X.structureMap V W h (x, OnePoint.some a)) =
      X.structureMap V' W' h' (move X hV x, OnePoint.some a') :=
  (X.structureMap_trans _ _ _ h hW.le x a 0).trans <|
    (congrArg (fun c => X.structureMap _ _ _ (x, OnePoint.some c))
      (Subtype.ext (by simp [ha]))).trans (X.structureMap_trans _ _ _ hV.le h' x 0 a').symm

theorem continuous_move (X : Prespectrum.{u, u} (univ : IndexingSet U))
    {V W : (univ : IndexingSet U)} (h : V.1 = W.1) : Continuous (move X h) :=
  (X.structureMap V W h.le).continuous.comp (continuous_id.prodMk continuous_const)

/-- The subspace `V × W` of `U × U'`. -/
abbrev level (V : (univ : IndexingSet U)) (W : (univ : IndexingSet U')) :
    (univ : IndexingSet (WithLp 2 (U × U'))) :=
  ⟨(V.1.prod W.1).comap (WithLp.linearEquiv 2 ℝ (U × U') : WithLp 2 (U × U') →ₗ[ℝ] U × U'), by
    have : FiniteDimensional ℝ V.1 := V.2
    have : FiniteDimensional ℝ W.1 := W.2
    show FiniteDimensional ℝ ↥((V.1.prod W.1).comap _)
    rw [Submodule.comap_equiv_eq_map_symm, LinearMap.prod_eq_sup_map]
    infer_instance⟩

theorem level_mono {V V' : (univ : IndexingSet U)} {W W' : (univ : IndexingSet U')}
    (h : V.1 ≤ V'.1) (h' : W.1 ≤ W'.1) : (level V W).1 ≤ (level V' W').1 :=
  fun _ hz => ⟨h hz.1, h' hz.2⟩

theorem level_congr {V V' : (univ : IndexingSet U)} {W W' : (univ : IndexingSet U')}
    (h : V.1 = V'.1) (h' : W.1 = W'.1) : (level V W).1 = (level V' W').1 :=
  le_antisymm (level_mono h.le h'.le) (level_mono h.ge h'.ge)

/-- The orthogonal complement of `V × W` in `V' × W'` consists of pairs. -/
theorem mem_level_diff (V V' : (univ : IndexingSet U)) (W W' : (univ : IndexingSet U'))
    (z : WithLp 2 (U × U')) :
    z ∈ (level V' W').1 ⊓ (level V W).1ᗮ ↔ z.fst ∈ V'.1 ⊓ V.1ᗮ ∧ z.snd ∈ W'.1 ⊓ W.1ᗮ := by
  refine ⟨fun ⟨h, h'⟩ => ⟨⟨h.1, fun v hv => ?_⟩, h.2, fun w hw => ?_⟩, fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ =>
    ⟨⟨h₁, h₃⟩, fun p hp => ?_⟩⟩
  · simpa using h' (toLp 2 (v, 0)) ⟨hv, W.1.zero_mem⟩
  · simpa using h' (toLp 2 (0, w)) ⟨V.1.zero_mem, hw⟩
  · rw [WithLp.prod_inner_apply]
    exact (congrArg₂ (· + ·) (h₂ _ hp.1) (h₄ _ hp.2)).trans (add_zero 0)

/-- The point `(a, b)` of the complement of `V × W` in `V' × W'`. -/
abbrev point {V V' : (univ : IndexingSet U)} {W W' : (univ : IndexingSet U')}
    (a : ↥(V'.1 ⊓ V.1ᗮ)) (b : ↥(W'.1 ⊓ W.1ᗮ)) : ↥((level V' W').1 ⊓ (level V W).1ᗮ) :=
  ⟨toLp 2 (a.1, b.1), (mem_level_diff V V' W W' _).2 ⟨a.2, b.2⟩⟩

end ExternalPairing

open ExternalPairing

/-! ### Pairings -/

/-- A pairing of `X` and `Y` with values in `Z`: maps `X V × Y W → Z (V × W)` that are based in each
variable, continuous on compact spaces and compatible with the structure maps. -/
@[ext]
structure ExternalPairing (X : Prespectrum.{u, u} (univ : IndexingSet U))
    (Y : Prespectrum.{u, u} (univ : IndexingSet U'))
    (Z : Prespectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))) where
  /-- The value at a pair of points. -/
  map : ∀ V W, X.space V → Y.space W → Z.space (level V W)
  continuous_comp : ∀ V W (K : CompHaus.{u}) (f : C(K, X.space V)) (g : C(K, Y.space W)),
    Continuous fun s => map V W (f s) (g s)
  map_base_left : ∀ V W y, map V W (X.base V) y = Z.base _
  map_base_right : ∀ V W x, map V W x (Y.base W) = Z.base _
  map_structureMap : ∀ (V V' : (univ : IndexingSet U)) (W W' : (univ : IndexingSet U'))
    (h : V.1 ≤ V'.1) (h' : W.1 ≤ W'.1) x y (a : ↥(V'.1 ⊓ V.1ᗮ)) (b : ↥(W'.1 ⊓ W.1ᗮ)),
    map V' W' (X.structureMap V V' h (x, OnePoint.some a))
        (Y.structureMap W W' h' (y, OnePoint.some b)) =
      Z.structureMap _ _ (level_mono h h') (map V W x y, OnePoint.some (point a b))

namespace ExternalPairing

section Prespectrum

variable {X : Prespectrum.{u, u} (univ : IndexingSet U)}
  {Y : Prespectrum.{u, u} (univ : IndexingSet U')}
  {Z Z' : Prespectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))}

theorem map_left (p : ExternalPairing X Y Z) {V V' : (univ : IndexingSet U)}
    {W : (univ : IndexingSet U')} (h : V.1 ≤ V'.1) (x : X.space V) (y : Y.space W)
    (a : ↥(V'.1 ⊓ V.1ᗮ)) :
    p.map V' W (X.structureMap V V' h (x, OnePoint.some a)) y =
      Z.structureMap (level V W) (level V' W) (level_mono h le_rfl)
        (p.map V W x y, OnePoint.some (point a 0)) :=
  (congrArg (p.map V' W _) (Y.structureMap_self W y).symm).trans
    (p.map_structureMap V V' W W h le_rfl x y a 0)

theorem map_right (p : ExternalPairing X Y Z) {V : (univ : IndexingSet U)}
    {W W' : (univ : IndexingSet U')} (h : W.1 ≤ W'.1) (x : X.space V) (y : Y.space W)
    (b : ↥(W'.1 ⊓ W.1ᗮ)) :
    p.map V W' x (Y.structureMap W W' h (y, OnePoint.some b)) =
      Z.structureMap (level V W) (level V W') (level_mono le_rfl h)
        (p.map V W x y, OnePoint.some (point 0 b)) :=
  (congrArg (p.map V W' · _) (X.structureMap_self V x).symm).trans
    (p.map_structureMap V V W W' le_rfl h x y 0 b)

theorem map_move (p : ExternalPairing X Y Z) {V V' : (univ : IndexingSet U)}
    {W W' : (univ : IndexingSet U')} (h : V.1 = V'.1) (h' : W.1 = W'.1) (x : X.space V)
    (y : Y.space W) :
    p.map V' W' (move X h x) (move Y h' y) = move Z (level_congr h h') (p.map V W x y) :=
  p.map_structureMap V V' W W' h.le h'.le x y 0 0

/-- A pairing followed by a map. -/
def comp (p : ExternalPairing X Y Z) (F : Z ⟶ Z') : ExternalPairing X Y Z' where
  map V W x y := F.map (level V W) (p.map V W x y)
  continuous_comp V W K f g := (F.map _).continuous.comp (p.continuous_comp V W K f g)
  map_base_left V W y := (congrArg _ (p.map_base_left V W y)).trans (F.map_base _)
  map_base_right V W x := (congrArg _ (p.map_base_right V W x)).trans (F.map_base _)
  map_structureMap V V' W W' h h' x y a b :=
    (congrArg _ (p.map_structureMap V V' W W' h h' x y a b)).trans (F.map_structureMap _ _ _ _)

end Prespectrum

/-! ### Parts of a spectrum -/

section Part

variable (T : Spectrum.{u, u} (univ : IndexingSet U)) (Q : ∀ V, T.obj.space V → Prop)
  (base : ∀ V, Q V (T.obj.base V))
  (push : ∀ V W h x a, Q V x → Q W (T.obj.structureMap V W h (x, a)))
  (lift : ∀ V W h x, (∀ a, Q W (T.obj.structureMap V W h (x, a))) → Q V x)

/-- The part of a spectrum with a property that suspension and its inverse preserve. -/
def part : Spectrum.{u, u} (univ : IndexingSet U) :=
  let X := T.obj
  let G : Prespectrum.{u, u} (univ : IndexingSet U) :=
    { space := fun V => {x : X.space V // Q V x}
      base := fun V => ⟨X.base V, base V⟩
      structureMap := fun V W h => ⟨fun p => ⟨X.structureMap V W h (p.1.1, p.2),
          push V W h p.1.1 p.2 p.1.2⟩,
        ((X.structureMap V W h).continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
      structureMap_base := fun V W h a => Subtype.ext (X.structureMap_base V W h a)
      structureMap_infty := fun V W h x => Subtype.ext (X.structureMap_infty V W h x.1)
      structureMap_self := fun V x => Subtype.ext (X.structureMap_self V x.1)
      structureMap_trans := fun V₁ V₂ V₃ h₁ h₂ x a b =>
        Subtype.ext (X.structureMap_trans V₁ V₂ V₃ h₁ h₂ x.1 a b) }
  ⟨G, fun V W h => by
    let incl : C(G.space W, X.space W) := ⟨Subtype.val, continuous_subtype_val⟩
    let J (φ : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (G.base W)) :
        ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (X.base W) :=
      ⟨incl.comp φ.1, congrArg Subtype.val φ.2⟩
    have hJ : IsEmbedding J :=
      .of_comp (((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _)
        continuous_subtype_val
        ((ContinuousMap.isEmbedding_postcomp incl IsEmbedding.subtypeVal).comp
          IsEmbedding.subtypeVal)
    have hX := T.property V W h
    refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨?_, fun φ => ?_⟩
    · exact .of_comp (Prespectrum.continuous_adjointStructureMap _ V W h) hJ.continuous
        (hX.isEmbedding.comp IsEmbedding.subtypeVal :)
    · obtain ⟨x, hx⟩ := hX.surjective (J φ)
      have hxQ : Q V x := lift V W h x fun a => by
        rw [show X.structureMap V W h (x, a) = (φ.1 a).1 from congrArg (fun ψ => ψ.1 a) hx]
        exact (φ.1 a).2
      exact ⟨⟨x, hxQ⟩,
        Subtype.ext (ContinuousMap.ext fun a => Subtype.ext (congrArg (fun ψ => ψ.1 a) hx))⟩⟩

/-- The inclusion of a part. -/
def partIncl : part T Q base push lift ⟶ T :=
  ObjectProperty.homMk
    { map := fun _ => ⟨Subtype.val, continuous_subtype_val⟩
      map_base := fun _ => rfl
      map_structureMap := fun _ _ _ _ => rfl }

variable {T Q}

/-- If the inclusion of a part has a section, the part is everything. -/
theorem of_section {f : T ⟶ part T Q base push lift}
    (hf : f ≫ partIncl T Q base push lift = 𝟙 T) (V : (univ : IndexingSet U)) (x : T.obj.space V) :
    Q V x := by
  rw [show x = (f.hom.map V x).1 from (congrArg (fun g : T ⟶ T => g.hom.map V x) hf).symm]
  exact (f.hom.map V x).2

end Part

/-! ### Universal pairings -/

section Universal

variable {X : Spectrum.{u, u} (univ : IndexingSet U)} {Y : Spectrum.{u, u} (univ : IndexingSet U')}
  {S Z : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))}
  {p : ExternalPairing X.obj Y.obj S.obj}

/-- A pairing is universal when the other ones arise from it by a unique map of spectra. -/
def IsUniversal (p : ExternalPairing X.obj Y.obj S.obj) : Prop :=
  ∀ (Z : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U'))))
    (q : ExternalPairing X.obj Y.obj Z.obj),
    ∃! F : S ⟶ Z, ∀ V W x y, F.hom.map (level V W) (p.map V W x y) = q.map V W x y

theorem IsUniversal.hom_ext (hp : p.IsUniversal) {F G : S ⟶ Z}
    (h : ∀ V W x y, F.hom.map (level V W) (p.map V W x y) =
      G.hom.map (level V W) (p.map V W x y)) : F = G :=
  (hp Z (p.comp G.hom)).unique h fun _ _ _ _ => rfl

/-- The map of a pairing. -/
def IsUniversal.lift (hp : p.IsUniversal) (q : ExternalPairing X.obj Y.obj Z.obj) : S ⟶ Z :=
  (hp Z q).choose

theorem IsUniversal.lift_map (hp : p.IsUniversal) (q : ExternalPairing X.obj Y.obj Z.obj)
    {V : (univ : IndexingSet U)} {W : (univ : IndexingSet U')} (x : X.obj.space V)
    (y : Y.obj.space W) : (hp.lift q).hom.map (level V W) (p.map V W x y) = q.map V W x y :=
  (hp Z q).choose_spec.1 V W x y

/-- Induction on the points of `X ∧ Y`: they are generated by the `x ∧ y`, base points, suspension
and desuspension. -/
theorem IsUniversal.induction (hp : p.IsUniversal) (Q : ∀ P, S.obj.space P → Prop)
    (of : ∀ V W x y, Q (level V W) (p.map V W x y)) (base : ∀ P, Q P (S.obj.base P))
    (push : ∀ P P' h x a, Q P x → Q P' (S.obj.structureMap P P' h (x, a)))
    (lift : ∀ P P' h x, (∀ a, Q P' (S.obj.structureMap P P' h (x, a))) → Q P x) : ∀ P x, Q P x := by
  let q : ExternalPairing X.obj Y.obj (part S Q base push lift).obj :=
    { map := fun V W x y => ⟨p.map V W x y, of V W x y⟩
      continuous_comp := fun V W K f g => (p.continuous_comp V W K f g).subtype_mk _
      map_base_left := fun V W y => Subtype.ext (p.map_base_left V W y)
      map_base_right := fun V W x => Subtype.ext (p.map_base_right V W x)
      map_structureMap := fun V V' W W' h h' x y a b =>
        Subtype.ext (p.map_structureMap V V' W W' h h' x y a b) }
  exact of_section base push lift (f := hp.lift q) <| hp.hom_ext fun V W x y =>
    congrArg Subtype.val (hp.lift_map q x y)

end Universal

/-! ### Pairings from maps of the first factor -/

section Slice

/-- The points of the complement of `V × W` in `V' × W` are the `(a, 0)`. -/
def complementLeft (W : (univ : IndexingSet U')) (V V' : (univ : IndexingSet U)) :
    ↥(V'.1 ⊓ V.1ᗮ) ≃ₜ ↥((level V' W).1 ⊓ (level V W).1ᗮ) where
  toFun a := point a 0
  invFun z := ⟨z.1.fst, ((mem_level_diff V V' W W _).1 z.2).1⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext rfl <|
    ((Submodule.mem_bot ℝ).1 <| (Submodule.inf_orthogonal_eq_bot W.1).le
      ((mem_level_diff V V' W W _).1 z.2).2).symm
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (Z : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U'))))

/-- The spectrum `V ↦ Z (V × W)`. -/
def slice (W : (univ : IndexingSet U')) : Spectrum.{u, u} (univ : IndexingSet U) :=
  ⟨{ space := fun V => Z.obj.space (level V W)
     base := fun V => Z.obj.base (level V W)
     structureMap := fun V V' h => (Z.obj.structureMap _ _ (level_mono h le_rfl)).comp
       ((ContinuousMap.id _).prodMap
         ((complementLeft W V V').onePointCongr : C(OnePoint _, OnePoint _)))
     structureMap_base := fun V V' h a => Z.obj.structureMap_base _ _ _ _
     structureMap_infty := fun V V' h x => by exact Z.obj.structureMap_infty _ _ _ x
     structureMap_self := fun V x =>
       (congrArg (fun c => Z.obj.structureMap _ _ le_rfl (x, OnePoint.some c))
         (Subtype.ext rfl)).trans (Z.obj.structureMap_self _ x)
     structureMap_trans := fun V₁ V₂ V₃ h₁ h₂ x a b =>
       (Z.obj.structureMap_trans _ _ _ (level_mono h₁ le_rfl) (level_mono h₂ le_rfl) x (point a 0)
         (point b 0)).trans (congrArg (fun c => Z.obj.structureMap _ _ _ (x, OnePoint.some c))
           (Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (add_zero _))))) },
   fun V V' h => Eq.subst (motive := IsHomeomorph) (by rfl)
    ((((complementLeft W V V').onePointCongr.symm.arrowCongr
      (Homeomorph.refl (Z.obj.space (level V' W)))).subtype
      (p := fun φ => φ ∞ = Z.obj.base (level V' W)) (q := fun φ => φ ∞ = Z.obj.base (level V' W))
      fun _ => Iff.rfl).isHomeomorph.comp (Z.property _ _ (level_mono h le_rfl)))⟩

/-- Suspension by `(0, b)`. -/
def pushRight {W W' : (univ : IndexingSet U')} (h : W.1 ≤ W'.1) (b : ↥(W'.1 ⊓ W.1ᗮ)) :
    slice Z W ⟶ slice Z W' :=
  ObjectProperty.homMk
    { map := fun V => (Z.obj.structureMap (level V W) (level V W') (level_mono le_rfl h)).comp
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (OnePoint.some (point 0 b))))
      map_base := fun W => Z.obj.structureMap_base _ _ _ _
      map_structureMap := fun V V' h' p => by
        obtain ⟨q, a⟩ := p
        induction a using OnePoint.rec with
        | infty =>
          exact (congrArg (fun y => Z.obj.structureMap _ _ _ (y, _))
            (Z.obj.structureMap_infty _ _ (level_mono h' le_rfl) q)).trans
              ((Z.obj.structureMap_base _ _ _ _).trans (Z.obj.structureMap_infty _ _ _ _).symm)
        | coe a =>
          exact (Z.obj.structureMap_trans _ _ _ (level_mono h' le_rfl) (level_mono le_rfl h) q _
            _).trans ((congrArg (fun c => Z.obj.structureMap _ _ _ (q, OnePoint.some c))
              (Subtype.ext (add_comm _ _))).trans
              (Z.obj.structureMap_trans _ _ _ (level_mono le_rfl h) (level_mono h' le_rfl) q _
                _).symm) }

/-- The maps from a compact space to `V ↦ Z (V × W)`. -/
abbrev sliceFamilies (W : (univ : IndexingSet U')) (K : CompHaus.{u}) :
    Spectrum.{u, u} (univ : IndexingSet U) :=
  ⟨(slice Z W).obj.cotensor K, Prespectrum.isSpectrum_cotensor K (slice Z W).property⟩

/-- Evaluation of a family. -/
def evalFamily (W : (univ : IndexingSet U')) {K : CompHaus.{u}} (k : K) :
    sliceFamilies Z W K ⟶ slice Z W :=
  ObjectProperty.homMk
    { map := fun V => ⟨fun q : C(K, (slice Z W).obj.space V) => q k,
        continuous_eval_const (F := C(K, (slice Z W).obj.space V)) k⟩
      map_base := fun _ => rfl
      map_structureMap := fun _ _ _ _ => rfl }

variable {Z} {T : Spectrum.{u, u} (univ : IndexingSet U)}
  {Y : Prespectrum.{u, u} (univ : IndexingSet U')}

/-- A pairing of `T` and `Y` from maps `T ⟶ Z (− × W)` for the points of `Y W`. -/
def ofMaps (h : ∀ W, Y.space W → (T ⟶ slice Z W))
    (family : ∀ W (K : CompHaus.{u}) (g : C(K, Y.space W)), ∃ H : T ⟶ sliceFamilies Z W K,
      ∀ k, H ≫ evalFamily Z W k = h W (g k))
    (base : ∀ W, h W (Y.base W) = ObjectProperty.homMk (Prespectrum.constHom _ _))
    (push : ∀ W W' (hW : W.1 ≤ W'.1) y b,
      h W' (Y.structureMap W W' hW (y, OnePoint.some b)) = h W y ≫ pushRight Z hW b) :
    ExternalPairing T.obj Y Z.obj where
  map V W x y := (h W y).hom.map V x
  continuous_comp V W K f g := by
    obtain ⟨H, hH⟩ := family W K g
    let G : C(K, C(K, (slice Z W).obj.space V)) := (H.hom.map V).comp f
    have hc : Continuous fun s => G s s := continuous_eval.comp (G.continuous.prodMk continuous_id)
    exact hc.congr fun s => congrArg (fun k : T ⟶ slice Z W => k.hom.map V (f s)) (hH s)
  map_base_left V W y := (h W y).hom.map_base V
  map_base_right V W x := congrArg (fun k : T ⟶ slice Z W => k.hom.map V x) (base W)
  map_structureMap V V' W W' hV hW x y a b := by
    refine (congrArg (fun k : T ⟶ slice Z W' => k.hom.map V'
      (T.obj.structureMap V V' hV (x, OnePoint.some a))) (push W W' hW y b)).trans ?_
    refine (congrArg ((pushRight Z hW b).hom.map V')
      ((h W y).hom.map_structureMap V V' hV (x, OnePoint.some a))).trans ?_
    refine (Z.obj.structureMap_trans (level V W) (level V' W) (level V' W') (level_mono hV le_rfl)
      (level_mono le_rfl hW) _ (point a 0) (point 0 b)).trans ?_
    exact congrArg (fun c => Z.obj.structureMap _ _ _ ((h W y).hom.map V x, OnePoint.some c))
      (Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (add_zero _) (zero_add _))))

/-- Suspension in the first factor preserves the points at which two pairings agree. -/
theorem eq_push (p q : ExternalPairing T.obj Y Z.obj) {V V' : (univ : IndexingSet U)}
    (h : V.1 ≤ V'.1) (x : T.obj.space V) (a) {W : (univ : IndexingSet U')} (y : Y.space W)
    (hx : p.map V W x y = q.map V W x y) : p.map V' W (T.obj.structureMap V V' h (x, a)) y =
      q.map V' W (T.obj.structureMap V V' h (x, a)) y := by
  induction a using OnePoint.rec with
  | infty => rw [T.obj.structureMap_infty, p.map_base_left, q.map_base_left]
  | coe a => rw [p.map_left, q.map_left, hx]

/-- Desuspension in the first factor preserves the points at which two pairings agree. -/
theorem eq_lift (p q : ExternalPairing T.obj Y Z.obj) {V V' : (univ : IndexingSet U)}
    (h : V.1 ≤ V'.1) (x : T.obj.space V) {W : (univ : IndexingSet U')} (y : Y.space W)
    (hx : ∀ a, p.map V' W (T.obj.structureMap V V' h (x, a)) y =
      q.map V' W (T.obj.structureMap V V' h (x, a)) y) : p.map V W x y = q.map V W x y := by
  refine (Z.property (level V W) (level V' W) (level_mono h le_rfl)).injective
    (Subtype.ext (ContinuousMap.ext fun c => ?_))
  induction c using OnePoint.rec with
  | infty => exact (Z.obj.structureMap_infty _ _ _ _).trans (Z.obj.structureMap_infty _ _ _ _).symm
  | coe c =>
    obtain ⟨a, rfl⟩ := (complementLeft W V V').surjective c
    exact (p.map_left h x y a).symm.trans ((hx (OnePoint.some a)).trans (q.map_left h x y a))

end Slice

/-! ### Spectra over isometric spaces -/

section Isometry

theorem mapIsometry_congr (f : U →ₗᵢ[ℝ] U') {V W : (univ : IndexingSet U)} (h : V.1 = W.1) :
    (mapIsometry f V).1 = (mapIsometry f W).1 :=
  congrArg (Submodule.map f.toLinearMap) h

theorem eq_map_map {f : U →ₗᵢ[ℝ] U'} {g : U' →ₗᵢ[ℝ] U} (h : Function.LeftInverse g f)
    (V : (univ : IndexingSet U)) : V.1 = (mapIsometry g (mapIsometry f V)).1 :=
  Submodule.ext fun x => ⟨fun hx => ⟨f x, ⟨x, hx, rfl⟩, h x⟩, by
    rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact (h y).symm ▸ hy⟩

/-- Moving to an equal level in a spectrum pulled back along an isometry. -/
theorem move_pullback (f : U →ₗᵢ[ℝ] U') (A : Spectrum.{u, u} (univ : IndexingSet U'))
    {V V' : (univ : IndexingSet U)} (h : V.1 = V'.1) (x : A.obj.space (mapIsometry f V)) :
    move ((Spectrum.pullback f).obj A).obj h x = move A.obj (mapIsometry_congr f h) x :=
  congrArg (fun c => A.obj.structureMap (mapIsometry f V) (mapIsometry f V') _ (x, OnePoint.some c))
    (Subtype.ext f.map_zero)

variable {f : U →ₗᵢ[ℝ] U'} {g : U' →ₗᵢ[ℝ] U} {A : Spectrum.{u, u} (univ : IndexingSet U)}
  {A' : Spectrum.{u, u} (univ : IndexingSet U')}

/-- Maps into a spectrum pulled back along an isometry commute with moving to an equal level. -/
theorem hom_move (T : A ⟶ (Spectrum.pullback f).obj A') {V W : (univ : IndexingSet U)}
    (h : V.1 = W.1) (x : A.obj.space V) :
    T.hom.map W (move A.obj h x) = move A'.obj (mapIsometry_congr f h) (T.hom.map V x) :=
  (T.hom.map_structureMap V W h.le (x, OnePoint.some 0)).trans (move_pullback f A' h _)

variable (A) in
/-- Pulling back along an isometry and along its inverse changes nothing but the levels. -/
def moveHom (h : Function.LeftInverse g f) :
    A ⟶ (Spectrum.pullback f).obj ((Spectrum.pullback g).obj A) :=
  ObjectProperty.homMk
    { map := fun V => ⟨move A.obj (eq_map_map h V), continuous_move _ _⟩
      map_base := fun V => A.obj.structureMap_base _ _ _ _
      map_structureMap := fun V W hV p => by
        obtain ⟨x, a⟩ := p
        induction a using OnePoint.rec with
        | infty =>
          exact (congrArg (move A.obj (eq_map_map h W)) (A.obj.structureMap_infty V W hV x)).trans
            ((A.obj.structureMap_base _ _ _ _).trans (A.obj.structureMap_infty _ _ _ _).symm)
        | coe a =>
          exact move_structureMap A.obj (eq_map_map h V) (eq_map_map h W) hV _ x a _ (h a.1) }

/-- Two maps of spectra over isometric spaces that are inverse to each other, up to the levels, are
isomorphisms. -/
theorem exists_iso_of_inverse (h : Function.LeftInverse g f) (h' : Function.LeftInverse f g)
    (T : A ⟶ (Spectrum.pullback f).obj A') (T' : A' ⟶ (Spectrum.pullback g).obj A)
    (h₁ : T ≫ (Spectrum.pullback f).map T' = moveHom A h)
    (h₂ : T' ≫ (Spectrum.pullback g).map T = moveHom A' h') :
    ∃ e : A ≅ (Spectrum.pullback f).obj A', e.hom = T := by
  refine ⟨ObjectProperty.isoMk _ (isoOfIsHomeomorph T.hom fun V => ?_), rfl⟩
  refine isHomeomorph_iff_exists_inverse.2 ⟨(T.hom.map V).continuous,
    fun y => move A.obj (eq_map_map h V).symm (T'.hom.map (mapIsometry f V) y), fun x => ?_,
    fun y => ?_, (continuous_move _ (eq_map_map h V).symm).comp (T'.hom.map _).continuous⟩
  · have e := congrArg (fun k : A ⟶ _ => k.hom.map V x) h₁
    exact (congrArg (move A.obj _) e).trans ((move_move A.obj (eq_map_map h V) _ x).trans
      (move_self _ x))
  · have e := congrArg (fun k : A' ⟶ _ => k.hom.map (mapIsometry f V) y) h₂
    exact (hom_move T _ _).trans ((congrArg (move A'.obj _) e).trans
      ((move_move A'.obj (eq_map_map h' _) _ y).trans (move_self A'.obj y :)))

end Isometry

/-! ### Commutativity -/

section Comm

variable (U U') in
/-- The isometry `(v, w) ↦ (w, v)`. -/
abbrev flip : WithLp 2 (U × U') →ₗᵢ[ℝ] WithLp 2 (U' × U) :=
  (LinearIsometryEquiv.withLpProdComm 2 ℝ U U').toLinearIsometry

theorem flip_level (V : (univ : IndexingSet U)) (W : (univ : IndexingSet U')) :
    (level W V).1 = (mapIsometry (flip U U') (level V W)).1 :=
  Submodule.ext fun z => ⟨fun h => ⟨toLp 2 (z.snd, z.fst), ⟨h.2, h.1⟩, rfl⟩, by
    rintro ⟨y, hy, rfl⟩
    exact ⟨hy.2, hy.1⟩⟩

section Swap

variable {X : Prespectrum.{u, u} (univ : IndexingSet U)}
  {Y : Prespectrum.{u, u} (univ : IndexingSet U')}
  {Z : Prespectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))}

/-- A pairing with its arguments exchanged. -/
def swap (p : ExternalPairing X Y Z) : ExternalPairing Y X (Z.pullback (flip U' U)) where
  map W V y x := move Z (flip_level W V) (p.map V W x y)
  continuous_comp W V K g f :=
    (continuous_move Z (flip_level W V)).comp (p.continuous_comp V W K f g)
  map_base_left W V x := (congrArg (move Z (flip_level W V)) (p.map_base_right V W x)).trans
    (Z.structureMap_base _ _ _ _)
  map_base_right W V y := (congrArg (move Z (flip_level W V)) (p.map_base_left V W y)).trans
    (Z.structureMap_base _ _ _ _)
  map_structureMap W W' V V' h' h y x b a :=
    (congrArg (move Z (flip_level W' V')) (p.map_structureMap V V' W W' h h' x y a b)).trans
      (move_structureMap Z (flip_level W V) (flip_level W' V') _ _ _ (point a b) _ rfl)

/-- The converse of exchanging the arguments. -/
def unswap (p : ExternalPairing Y X (Z.pullback (flip U' U))) : ExternalPairing X Y Z where
  map V W x y := move Z (flip_level W V).symm (p.map W V y x)
  continuous_comp V W K f g :=
    (continuous_move Z (flip_level W V).symm).comp (p.continuous_comp W V K g f)
  map_base_left V W y := (congrArg (move Z (flip_level W V).symm) (p.map_base_right W V y)).trans
    (Z.structureMap_base _ _ _ _)
  map_base_right V W x := (congrArg (move Z (flip_level W V).symm) (p.map_base_left W V x)).trans
    (Z.structureMap_base _ _ _ _)
  map_structureMap V V' W W' h h' x y a b :=
    (congrArg (move Z (flip_level W' V').symm) (p.map_structureMap W W' V V' h' h y x b a)).trans
      (move_structureMap Z (flip_level W V).symm (flip_level W' V').symm _ _ _ _ (point a b) rfl)

end Swap

variable {X : Spectrum.{u, u} (univ : IndexingSet U)} {Y : Spectrum.{u, u} (univ : IndexingSet U')}
  {S : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))}
  {S' : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U' × U)))}
  {p : ExternalPairing X.obj Y.obj S.obj} {q : ExternalPairing Y.obj X.obj S'.obj}

/-- The map `x ∧ y ↦ y ∧ x`. -/
def IsUniversal.flipHom (hp : p.IsUniversal) (q : ExternalPairing Y.obj X.obj S'.obj) :
    S ⟶ (Spectrum.pullback (flip U U')).obj S' :=
  hp.lift (Z := (Spectrum.pullback (flip U U')).obj S') q.swap

theorem IsUniversal.flipHom_map (hp : p.IsUniversal) (q : ExternalPairing Y.obj X.obj S'.obj)
    {V : (univ : IndexingSet U)} {W : (univ : IndexingSet U')} (x : X.obj.space V)
    (y : Y.obj.space W) : (hp.flipHom q).hom.map (level V W) (p.map V W x y) =
      move S'.obj (flip_level V W) (q.map W V y x) :=
  hp.lift_map (Z := (Spectrum.pullback (flip U U')).obj S') q.swap x y

theorem IsUniversal.flipHom_flipHom (hp : p.IsUniversal) (hq : q.IsUniversal) :
    hp.flipHom q ≫ (Spectrum.pullback (flip U U')).map (hq.flipHom p) = moveHom S fun _ => rfl :=
  hp.hom_ext fun V W x y => by
    refine (congrArg ((hq.flipHom p).hom.map _) (hp.flipHom_map q x y)).trans ?_
    refine (hom_move (hq.flipHom p) (flip_level V W) (q.map W V y x)).trans ?_
    exact (congrArg (move S.obj _) (hq.flipHom_map p y x)).trans
      (move_move S.obj (flip_level W V) _ (p.map V W x y))

/-- The smash product is commutative: `X ∧ Y` is `Y ∧ X` pulled back along `(v, w) ↦ (w, v)`, by
`x ∧ y ↦ y ∧ x`. -/
theorem IsUniversal.exists_comm (hp : p.IsUniversal) (hq : q.IsUniversal) :
    ∃ e : S ≅ (Spectrum.pullback (flip U U')).obj S', ∀ V W x y,
      e.hom.hom.map (level V W) (p.map V W x y) = move S'.obj (flip_level V W) (q.map W V y x) := by
  obtain ⟨e, he⟩ := exists_iso_of_inverse (fun _ => rfl) (fun _ => rfl) _ _
    (hp.flipHom_flipHom hq) (hq.flipHom_flipHom hp)
  exact ⟨e, fun V W x y => he ▸ hp.flipHom_map q x y⟩

end Comm

/-! ### Associativity -/

/-- A pairing of three factors. -/
structure Triple (X : Prespectrum.{u, u} (univ : IndexingSet U))
    (Y : Prespectrum.{u, u} (univ : IndexingSet U'))
    (W : Prespectrum.{u, u} (univ : IndexingSet U''))
    (Z : Prespectrum.{u, u} (univ : IndexingSet (WithLp 2 (WithLp 2 (U × U') × U'')))) where
  /-- The value at a triple of points. -/
  map : ∀ V V' V'', X.space V → Y.space V' → W.space V'' → Z.space (level (level V V') V'')
  continuous_comp : ∀ V V' V'' (K : CompHaus.{u}) (f : C(K, X.space V)) (g : C(K, Y.space V'))
    (k : C(K, W.space V'')), Continuous fun s => map V V' V'' (f s) (g s) (k s)
  map_base_left : ∀ V V' V'' y w, map V V' V'' (X.base V) y w = Z.base _
  map_base_middle : ∀ V V' V'' x w, map V V' V'' x (Y.base V') w = Z.base _
  map_base_right : ∀ V V' V'' x y, map V V' V'' x y (W.base V'') = Z.base _
  map_structureMap : ∀ (V₁ V₂ : (univ : IndexingSet U)) (V₁' V₂' : (univ : IndexingSet U'))
    (V₁'' V₂'' : (univ : IndexingSet U'')) (h : V₁.1 ≤ V₂.1) (h' : V₁'.1 ≤ V₂'.1)
    (h'' : V₁''.1 ≤ V₂''.1) x y w (a : ↥(V₂.1 ⊓ V₁.1ᗮ)) (b : ↥(V₂'.1 ⊓ V₁'.1ᗮ))
    (c : ↥(V₂''.1 ⊓ V₁''.1ᗮ)),
    map V₂ V₂' V₂'' (X.structureMap V₁ V₂ h (x, OnePoint.some a))
        (Y.structureMap V₁' V₂' h' (y, OnePoint.some b))
        (W.structureMap V₁'' V₂'' h'' (w, OnePoint.some c)) =
      Z.structureMap _ _ (level_mono (level_mono h h') h'')
        (map V₁ V₁' V₁'' x y w, OnePoint.some (point (point a b) c))

namespace Triple

variable {X : Spectrum.{u, u} (univ : IndexingSet U)} {Y : Spectrum.{u, u} (univ : IndexingSet U')}
  {W : Prespectrum.{u, u} (univ : IndexingSet U'')}
  {S : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))}
  {p : ExternalPairing X.obj Y.obj S.obj}
  {Z : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (WithLp 2 (U × U') × U'')))}

/-- The pairing of the first two factors at a compact family of points of the third. -/
def family (t : Triple X.obj Y.obj W Z.obj) {V'' : (univ : IndexingSet U'')}
    (K : CompHaus.{u}) (g : C(K, W.space V'')) :
    ExternalPairing X.obj Y.obj (sliceFamilies Z V'' K).obj where
  map V V' x y := ⟨fun k => t.map V V' V'' x y (g k),
    t.continuous_comp V V' V'' K (.const K x) (.const K y) g⟩
  continuous_comp V V' S e f := ContinuousMap.continuous_of_continuous_uncurry _ <|
    t.continuous_comp V V' V'' (CompHaus.of (S × K)) (e.comp .fst) (f.comp .fst) (g.comp .snd)
  map_base_left V V' y := ContinuousMap.ext fun k => t.map_base_left V V' V'' y (g k)
  map_base_right V V' x := ContinuousMap.ext fun k => t.map_base_middle V V' V'' x (g k)
  map_structureMap V₁ V₂ V₁' V₂' h h' x y a b := ContinuousMap.ext fun k =>
    (congrArg (t.map _ _ _ _ _) (W.structureMap_self V'' (g k)).symm).trans
      (t.map_structureMap V₁ V₂ V₁' V₂' V'' V'' h h' le_rfl x y (g k) a b 0)

theorem family_map (hp : p.IsUniversal) (t : Triple X.obj Y.obj W Z.obj)
    {V'' : (univ : IndexingSet U'')} (K : CompHaus.{u}) (g : C(K, W.space V'')) (k : K)
    {V : (univ : IndexingSet U)} {V' : (univ : IndexingSet U')} (x : X.obj.space V)
    (y : Y.obj.space V') : (hp.lift (t.family K g) ≫ evalFamily Z V'' k).hom.map (level V V')
      (p.map V V' x y) = t.map V V' V'' x y (g k) :=
  congrArg ((evalFamily Z V'' k).hom.map (level V V')) (hp.lift_map (t.family K g) x y)

/-- The map out of `X ∧ Y` at a point of the third factor. -/
def atPoint (hp : p.IsUniversal) (t : Triple X.obj Y.obj W Z.obj) (V'' : (univ : IndexingSet U''))
    (w : W.space V'') : S ⟶ slice Z V'' :=
  hp.lift (t.family (CompHaus.of PUnit) (.const _ w)) ≫ evalFamily Z V'' PUnit.unit

theorem atPoint_map (hp : p.IsUniversal) (t : Triple X.obj Y.obj W Z.obj)
    {V'' : (univ : IndexingSet U'')} (w : W.space V'') {V : (univ : IndexingSet U)}
    {V' : (univ : IndexingSet U')} (x : X.obj.space V) (y : Y.obj.space V') :
    (t.atPoint hp V'' w).hom.map (level V V') (p.map V V' x y) = t.map V V' V'' x y w :=
  t.family_map hp _ _ _ x y

/-- A pairing of three factors gives one of `X ∧ Y` and `W`. -/
def pairing (hp : p.IsUniversal) (t : Triple X.obj Y.obj W Z.obj) : ExternalPairing S.obj W Z.obj :=
  .ofMaps (t.atPoint hp)
    (fun _ K g => ⟨hp.lift (t.family K g), fun k => hp.hom_ext
      fun _ _ x y => (t.family_map hp K g k x y).trans (t.atPoint_map hp (g k) x y).symm⟩)
    (fun V'' => hp.hom_ext fun V V' x y => (t.atPoint_map hp _ x y).trans
      (t.map_base_right V V' V'' x y))
    fun V₁'' V₂'' h w c => hp.hom_ext fun V V' x y => by
      refine (t.atPoint_map hp _ x y).trans (Eq.trans ?_
        (congrArg ((pushRight Z h c).hom.map (level V V')) (t.atPoint_map hp w x y)).symm)
      refine Eq.trans ?_ (t.map_structureMap V V V' V' V₁'' V₂'' le_rfl le_rfl h x y w 0 0 c)
      rw [X.obj.structureMap_self, Y.obj.structureMap_self]

theorem pairing_map (hp : p.IsUniversal) (t : Triple X.obj Y.obj W Z.obj)
    {V : (univ : IndexingSet U)} {V' : (univ : IndexingSet U')} {V'' : (univ : IndexingSet U'')}
    (x : X.obj.space V) (y : Y.obj.space V') (w : W.space V'') :
    (t.pairing hp).map (level V V') V'' (p.map V V' x y) w = t.map V V' V'' x y w :=
  t.atPoint_map hp w x y

end Triple

section Assoc

/-- Suspension in the second factor preserves the points at which two pairings agree. -/
theorem eq_push_right {X : Prespectrum.{u, u} (univ : IndexingSet U)}
    {Y : Spectrum.{u, u} (univ : IndexingSet U')}
    {Z : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))}
    (p q : ExternalPairing X Y.obj Z.obj) {W W' : (univ : IndexingSet U')} (h : W.1 ≤ W'.1)
    (y : Y.obj.space W) (b) {V : (univ : IndexingSet U)} (x : X.space V)
    (hy : p.map V W x y = q.map V W x y) : p.map V W' x (Y.obj.structureMap W W' h (y, b)) =
      q.map V W' x (Y.obj.structureMap W W' h (y, b)) :=
  move_injective Z.obj (flip_level W' V) <| eq_push (Z := (Spectrum.pullback (flip U' U)).obj Z)
    p.swap q.swap h y b x (congrArg (move Z.obj (flip_level W V)) hy)

/-- Desuspension in the second factor preserves the points at which two pairings agree. -/
theorem eq_lift_right {X : Prespectrum.{u, u} (univ : IndexingSet U)}
    {Y : Spectrum.{u, u} (univ : IndexingSet U')}
    {Z : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))}
    (p q : ExternalPairing X Y.obj Z.obj) {W W' : (univ : IndexingSet U')} (h : W.1 ≤ W'.1)
    (y : Y.obj.space W) {V : (univ : IndexingSet U)} (x : X.space V)
    (hy : ∀ b, p.map V W' x (Y.obj.structureMap W W' h (y, b)) =
      q.map V W' x (Y.obj.structureMap W W' h (y, b))) : p.map V W x y = q.map V W x y :=
  move_injective Z.obj (flip_level W V) <| eq_lift (Z := (Spectrum.pullback (flip U' U)).obj Z)
    p.swap q.swap h y x fun b => congrArg (move Z.obj (flip_level W' V)) (hy b)

variable (U U' U'') in
/-- The isometry `((u, v), w) ↦ (u, (v, w))`. -/
abbrev assoc : WithLp 2 (WithLp 2 (U × U') × U'') →ₗᵢ[ℝ] WithLp 2 (U × WithLp 2 (U' × U'')) :=
  (LinearIsometryEquiv.withLpProdAssoc 2 ℝ U U' U'').toLinearIsometry

variable (U U' U'') in
/-- The isometry `(u, (v, w)) ↦ ((u, v), w)`. -/
abbrev unassoc : WithLp 2 (U × WithLp 2 (U' × U'')) →ₗᵢ[ℝ] WithLp 2 (WithLp 2 (U × U') × U'') :=
  (LinearIsometryEquiv.withLpProdAssoc 2 ℝ U U' U'').symm.toLinearIsometry

theorem assoc_level (V : (univ : IndexingSet U)) (V' : (univ : IndexingSet U'))
    (V'' : (univ : IndexingSet U'')) : (level V (level V' V'')).1 =
      (mapIsometry (assoc U U' U'') (level (level V V') V'')).1 :=
  Submodule.ext fun z => ⟨fun h => ⟨toLp 2 (toLp 2 (z.fst, z.snd.fst), z.snd.snd),
    ⟨⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩, by
    rintro ⟨y, hy, rfl⟩
    exact ⟨hy.1.1, hy.1.2, hy.2⟩⟩

theorem unassoc_level (V : (univ : IndexingSet U)) (V' : (univ : IndexingSet U'))
    (V'' : (univ : IndexingSet U'')) : (level (level V V') V'').1 =
      (mapIsometry (unassoc U U' U'') (level V (level V' V''))).1 :=
  Submodule.ext fun z => ⟨fun h => ⟨toLp 2 (z.fst.fst, toLp 2 (z.fst.snd, z.snd)),
    ⟨h.1.1, h.1.2, h.2⟩, rfl⟩, by
    rintro ⟨y, hy, rfl⟩
    exact ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩⟩

theorem unassoc_flip_level (V : (univ : IndexingSet U)) (V' : (univ : IndexingSet U'))
    (V'' : (univ : IndexingSet U'')) : (level (level V V') V'').1 =
      (mapIsometry (unassoc U U' U'')
        (mapIsometry (flip (WithLp 2 (U' × U'')) U) (level (level V' V'') V))).1 :=
  (unassoc_level V V' V'').trans (mapIsometry_congr _ (flip_level (level V' V'') V))

variable {X : Spectrum.{u, u} (univ : IndexingSet U)} {Y : Spectrum.{u, u} (univ : IndexingSet U')}
  {W : Spectrum.{u, u} (univ : IndexingSet U'')}
  {S : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))}
  {p : ExternalPairing X.obj Y.obj S.obj}
  {S' : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U' × U'')))}
  {q : ExternalPairing Y.obj W.obj S'.obj}
  {R Z : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (WithLp 2 (U × U') × U'')))}
  {r : ExternalPairing S.obj W.obj R.obj}
  {R' Z' : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × WithLp 2 (U' × U''))))}
  {r' : ExternalPairing X.obj S'.obj R'.obj}

/-- A map out of `(X ∧ Y) ∧ W` is determined by its values at the `(x ∧ y) ∧ w`. -/
theorem hom_ext_left (hp : p.IsUniversal) (hr : r.IsUniversal) {F G : R ⟶ Z}
    (h : ∀ V V' V'' x y w, F.hom.map _ (r.map _ V'' (p.map V V' x y) w) =
      G.hom.map _ (r.map _ V'' (p.map V V' x y) w)) : F = G :=
  hr.hom_ext fun P V'' s w => by
    refine hp.induction (fun P s => (r.comp F.hom).map P V'' s w = (r.comp G.hom).map P V'' s w)
      (fun V V' x y => h V V' V'' x y w) (fun P => ?_)
      (fun P P' h s a hs => eq_push _ _ h s a w hs) (fun P P' h s hs => eq_lift _ _ h s w hs) P s
    rw [map_base_left, map_base_left]

/-- A map out of `X ∧ (Y ∧ W)` is determined by its values at the `x ∧ (y ∧ w)`. -/
theorem hom_ext_right (hq : q.IsUniversal) (hr : r'.IsUniversal) {F G : R' ⟶ Z'}
    (h : ∀ V V' V'' x y w, F.hom.map _ (r'.map V _ x (q.map V' V'' y w)) =
      G.hom.map _ (r'.map V _ x (q.map V' V'' y w))) : F = G :=
  hr.hom_ext fun V P x s => by
    refine hq.induction (fun P s => (r'.comp F.hom).map V P x s = (r'.comp G.hom).map V P x s)
      (fun V' V'' y w => h V V' V'' x y w) (fun P => ?_)
      (fun P P' h s a hs => eq_push_right _ _ h s a x hs)
      (fun P P' h s hs => eq_lift_right _ _ h s x hs) P s
    rw [map_base_right, map_base_right]

/-- The pairing `(x, y, w) ↦ x ∧ (y ∧ w)`. -/
def assocTriple (q : ExternalPairing Y.obj W.obj S'.obj)
    (r' : ExternalPairing X.obj S'.obj R'.obj) :
    Triple X.obj Y.obj W.obj ((Spectrum.pullback (assoc U U' U'')).obj R').obj where
  map V V' V'' x y w := move R'.obj (assoc_level V V' V'') (r'.map V _ x (q.map V' V'' y w))
  continuous_comp V V' V'' K f g k := (continuous_move R'.obj (assoc_level V V' V'')).comp
    (r'.continuous_comp V _ K f ⟨_, q.continuous_comp V' V'' K g k⟩)
  map_base_left V V' V'' y w := (congrArg (move R'.obj (assoc_level V V' V''))
    (r'.map_base_left V _ _)).trans (R'.obj.structureMap_base _ _ _ _)
  map_base_middle V V' V'' x w := (congrArg (move R'.obj (assoc_level V V' V''))
    ((congrArg (r'.map V _ x) (q.map_base_left V' V'' w)).trans (r'.map_base_right V _ x))).trans
      (R'.obj.structureMap_base _ _ _ _)
  map_base_right V V' V'' x y := (congrArg (move R'.obj (assoc_level V V' V''))
    ((congrArg (r'.map V _ x) (q.map_base_right V' V'' y)).trans (r'.map_base_right V _ x))).trans
      (R'.obj.structureMap_base _ _ _ _)
  map_structureMap V₁ V₂ V₁' V₂' V₁'' V₂'' h h' h'' x y w a b c := by
    refine (congrArg (move R'.obj (assoc_level V₂ V₂' V₂'')) ((congrArg (r'.map V₂ _ _)
      (q.map_structureMap V₁' V₂' V₁'' V₂'' h' h'' y w b c)).trans (r'.map_structureMap V₁ V₂ _ _ h
        (level_mono h' h'') x _ a (point b c)))).trans ?_
    exact move_structureMap R'.obj (assoc_level V₁ V₁' V₁'') (assoc_level V₂ V₂' V₂'') _ _ _
      (point a (point b c)) _ rfl

/-- The map `(x ∧ y) ∧ w ↦ x ∧ (y ∧ w)`. -/
def assocHom (hp : p.IsUniversal) (hr : r.IsUniversal) (q : ExternalPairing Y.obj W.obj S'.obj)
    (r' : ExternalPairing X.obj S'.obj R'.obj) : R ⟶ (Spectrum.pullback (assoc U U' U'')).obj R' :=
  hr.lift ((assocTriple q r').pairing hp)

theorem assocHom_map (hp : p.IsUniversal) (hr : r.IsUniversal)
    (q : ExternalPairing Y.obj W.obj S'.obj) (r' : ExternalPairing X.obj S'.obj R'.obj)
    {V : (univ : IndexingSet U)} {V' : (univ : IndexingSet U')} {V'' : (univ : IndexingSet U'')}
    (x : X.obj.space V) (y : Y.obj.space V') (w : W.obj.space V'') :
    (assocHom hp hr q r').hom.map (level (level V V') V'') (r.map _ V'' (p.map V V' x y) w) =
      move R'.obj (assoc_level V V' V'') (r'.map V _ x (q.map V' V'' y w)) :=
  (hr.lift_map _ (p.map V V' x y) w).trans ((assocTriple q r').pairing_map hp x y w)

/-- The pairing `(y, w, x) ↦ (x ∧ y) ∧ w`. -/
def unassocTriple (p : ExternalPairing X.obj Y.obj S.obj) (r : ExternalPairing S.obj W.obj R.obj) :
    Triple Y.obj W.obj X.obj ((Spectrum.pullback (flip (WithLp 2 (U' × U'')) U)).obj
      ((Spectrum.pullback (unassoc U U' U'')).obj R)).obj where
  map V' V'' V y w x := move R.obj (unassoc_flip_level V V' V'') (r.map _ V'' (p.map V V' x y) w)
  continuous_comp V' V'' V K g k f := (continuous_move R.obj (unassoc_flip_level V V' V'')).comp
    (r.continuous_comp _ V'' K ⟨_, p.continuous_comp V V' K f g⟩ k)
  map_base_left V' V'' V w x := (congrArg (move R.obj (unassoc_flip_level V V' V''))
    ((congrArg (r.map _ V'' · w) (p.map_base_right V V' x)).trans (r.map_base_left _ V'' w))).trans
      (R.obj.structureMap_base _ _ _ _)
  map_base_middle V' V'' V y x := (congrArg (move R.obj (unassoc_flip_level V V' V''))
    (r.map_base_right _ V'' _)).trans (R.obj.structureMap_base _ _ _ _)
  map_base_right V' V'' V y w := (congrArg (move R.obj (unassoc_flip_level V V' V''))
    ((congrArg (r.map _ V'' · w) (p.map_base_left V V' y)).trans (r.map_base_left _ V'' w))).trans
      (R.obj.structureMap_base _ _ _ _)
  map_structureMap V₁' V₂' V₁'' V₂'' V₁ V₂ h' h'' h y w x b c a := by
    refine (congrArg (move R.obj (unassoc_flip_level V₂ V₂' V₂'')) ((congrArg (r.map _ V₂'' · _)
      (p.map_structureMap V₁ V₂ V₁' V₂' h h' x y a b)).trans (r.map_structureMap _ _ V₁'' V₂''
        (level_mono h h') h'' _ w (point a b) c))).trans ?_
    exact move_structureMap R.obj (unassoc_flip_level V₁ V₁' V₁'') (unassoc_flip_level V₂ V₂' V₂'')
      _ _ _ (point (point a b) c) _ rfl

/-- The map `x ∧ (y ∧ w) ↦ (x ∧ y) ∧ w`. -/
def unassocHom (hq : q.IsUniversal) (hr : r'.IsUniversal) (p : ExternalPairing X.obj Y.obj S.obj)
    (r : ExternalPairing S.obj W.obj R.obj) :
    R' ⟶ (Spectrum.pullback (unassoc U U' U'')).obj R :=
  hr.lift ((unassocTriple p r).pairing hq).unswap

theorem unassocHom_map (hq : q.IsUniversal) (hr : r'.IsUniversal)
    (p : ExternalPairing X.obj Y.obj S.obj) (r : ExternalPairing S.obj W.obj R.obj)
    {V : (univ : IndexingSet U)} {V' : (univ : IndexingSet U')} {V'' : (univ : IndexingSet U'')}
    (x : X.obj.space V) (y : Y.obj.space V') (w : W.obj.space V'') :
    (unassocHom hq hr p r).hom.map (level V (level V' V'')) (r'.map V _ x (q.map V' V'' y w)) =
      move R.obj (unassoc_level V V' V'') (r.map _ V'' (p.map V V' x y) w) := by
  refine (hr.lift_map _ x (q.map V' V'' y w)).trans ?_
  refine (move_pullback (unassoc U U' U'') R (flip_level (level V' V'') V).symm _).trans ?_
  refine (congrArg (move R.obj _) ((unassocTriple p r).pairing_map hq y w x)).trans ?_
  exact move_move R.obj (unassoc_flip_level V V' V'') _ (r.map _ V'' (p.map V V' x y) w)

theorem assocHom_unassocHom (hp : p.IsUniversal) (hq : q.IsUniversal) (hr : r.IsUniversal)
    (hr' : r'.IsUniversal) : assocHom hp hr q r' ≫
      (Spectrum.pullback (assoc U U' U'')).map (unassocHom hq hr' p r) = moveHom R fun _ => rfl :=
  hom_ext_left hp hr fun V V' V'' x y w => by
    refine (congrArg ((unassocHom hq hr' p r).hom.map _) (assocHom_map hp hr q r' x y w)).trans ?_
    refine (hom_move (unassocHom hq hr' p r) (assoc_level V V' V'')
      (r'.map V _ x (q.map V' V'' y w))).trans ?_
    exact (congrArg (move R.obj _) (unassocHom_map hq hr' p r x y w)).trans
      (move_move R.obj (unassoc_level V V' V'') _ (r.map _ V'' (p.map V V' x y) w))

theorem unassocHom_assocHom (hp : p.IsUniversal) (hq : q.IsUniversal) (hr : r.IsUniversal)
    (hr' : r'.IsUniversal) : unassocHom hq hr' p r ≫
      (Spectrum.pullback (unassoc U U' U'')).map (assocHom hp hr q r') = moveHom R' fun _ => rfl :=
  hom_ext_right hq hr' fun V V' V'' x y w => by
    refine (congrArg ((assocHom hp hr q r').hom.map _) (unassocHom_map hq hr' p r x y w)).trans ?_
    refine (hom_move (assocHom hp hr q r') (unassoc_level V V' V'')
      (r.map _ V'' (p.map V V' x y) w)).trans ?_
    exact (congrArg (move R'.obj _) (assocHom_map hp hr q r' x y w)).trans
      (move_move R'.obj (assoc_level V V' V'') _ (r'.map V _ x (q.map V' V'' y w)))

/-- The smash product is associative: `(X ∧ Y) ∧ W` is `X ∧ (Y ∧ W)` pulled back along
`((u, v), w) ↦ (u, (v, w))`, by `(x ∧ y) ∧ w ↦ x ∧ (y ∧ w)`. -/
theorem IsUniversal.exists_assoc (hp : p.IsUniversal) (hq : q.IsUniversal) (hr : r.IsUniversal)
    (hr' : r'.IsUniversal) :
    ∃ e : R ≅ (Spectrum.pullback (assoc U U' U'')).obj R', ∀ V V' V'' x y w,
      e.hom.hom.map (level (level V V') V'') (r.map _ V'' (p.map V V' x y) w) =
        move R'.obj (assoc_level V V' V'') (r'.map V _ x (q.map V' V'' y w)) := by
  obtain ⟨e, he⟩ := exists_iso_of_inverse (fun _ => rfl) (fun _ => rfl) _ _
    (assocHom_unassocHom hp hq hr hr') (unassocHom_assocHom hp hq hr hr')
  exact ⟨e, fun V V' V'' x y w => he ▸ assocHom_map hp hr q r' x y w⟩

end Assoc

/-! ### The unit -/

section Unit

/-- The zero subspace. -/
abbrev zeroLevel (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    (univ : IndexingSet U) :=
  ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ U) from inferInstance⟩

/-- A point at zero through which evaluation at zero is representable: the unit of the sphere
spectrum. -/
def Represents {E : Spectrum.{u, u} (univ : IndexingSet U)} (e : E.obj.space (zeroLevel U)) :
    Prop :=
  ∀ Z : Spectrum.{u, u} (univ : IndexingSet U),
    Function.Bijective fun f : E ⟶ Z => f.hom.map (zeroLevel U) e

variable {E : Spectrum.{u, u} (univ : IndexingSet U)} {e : E.obj.space (zeroLevel U)}
  {Y : Spectrum.{u, u} (univ : IndexingSet U')}
  {S Z : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))}
  {p : ExternalPairing E.obj Y.obj S.obj}
  {g : U' →ₗᵢ[ℝ] WithLp 2 (U × U')}

/-- The points of the sphere spectrum are generated by the unit, base points, suspension and
desuspension. -/
theorem Represents.induction (he : Represents e) (Q : ∀ V, E.obj.space V → Prop)
    (of : Q _ e) (base : ∀ V, Q V (E.obj.base V))
    (push : ∀ V V' h x a, Q V x → Q V' (E.obj.structureMap V V' h (x, a)))
    (lift : ∀ V V' h x, (∀ a, Q V' (E.obj.structureMap V V' h (x, a))) → Q V x) : ∀ V x, Q V x := by
  obtain ⟨f, hf⟩ := (he (part E Q base push lift)).surjective ⟨e, of⟩
  exact of_section base push lift (f := f) ((he E).injective (congrArg Subtype.val hf))

theorem unit_level (hg : ∀ w, g w = toLp 2 (0, w)) (W : (univ : IndexingSet U')) :
    (mapIsometry g W).1 = (level (zeroLevel U) W).1 :=
  Submodule.ext fun z => ⟨by
    rintro ⟨w, hw, rfl⟩
    exact (hg w).symm ▸ ⟨(zeroLevel U).1.zero_mem, hw⟩, fun h =>
    ⟨z.snd, h.2, (hg _).trans (WithLp.ofLp_injective 2 (Prod.ext ((Submodule.mem_bot ℝ).1 h.1).symm
      rfl))⟩⟩

/-- A map out of `S ∧ Y` is determined by its values at the `1 ∧ y`. -/
theorem hom_ext_unit (hp : p.IsUniversal) (he : Represents e) {F G : S ⟶ Z}
    (h : ∀ W y, F.hom.map _ (p.map _ W e y) = G.hom.map _ (p.map _ W e y)) : F = G :=
  hp.hom_ext fun V W s y => by
    refine he.induction (fun V s => (p.comp F.hom).map V W s y = (p.comp G.hom).map V W s y)
      (h W y) (fun V => ?_) (fun V V' h s a hs => eq_push _ _ h s a y hs)
      (fun V V' h s hs => eq_lift _ _ h s y hs) V s
    rw [map_base_left, map_base_left]

/-- The maps `S ⟶ Z (− × W)` of a map of `Y` to the restriction of `Z`. -/
def ofUnit (he : Represents e) (hg : ∀ w, g w = toLp 2 (0, w))
    (f : Y ⟶ (Spectrum.pullback g).obj Z) (W : (univ : IndexingSet U')) (y : Y.obj.space W) :
    E ⟶ slice Z W :=
  ((he (slice Z W)).surjective (move Z.obj (unit_level hg W) (f.hom.map W y))).choose

theorem ofUnit_map (he : Represents e) (hg : ∀ w, g w = toLp 2 (0, w))
    (f : Y ⟶ (Spectrum.pullback g).obj Z) {W : (univ : IndexingSet U')} (y : Y.obj.space W) :
    (ofUnit he hg f W y).hom.map _ e = move Z.obj (unit_level hg W) (f.hom.map W y) :=
  ((he (slice Z W)).surjective (move Z.obj (unit_level hg W) (f.hom.map W y))).choose_spec

/-- The pairing `S ∧ Y → Z` of a map of `Y` to the restriction of `Z`. -/
def unitPairing (he : Represents e) (hg : ∀ w, g w = toLp 2 (0, w))
    (f : Y ⟶ (Spectrum.pullback g).obj Z) : ExternalPairing E.obj Y.obj Z.obj :=
  .ofMaps (ofUnit he hg f)
    (fun W K k => by
      obtain ⟨H, hH⟩ := (he (sliceFamilies Z W K)).surjective
        (((⟨_, continuous_move Z.obj (unit_level hg W)⟩ : C(_, _)).comp (f.hom.map W)).comp k)
      exact ⟨H, fun s => (he _).injective ((congrArg (fun q : C(K, _) => q s) hH).trans
        (ofUnit_map he hg f (k s)).symm)⟩)
    (fun W => (he _).injective ((ofUnit_map he hg f _).trans
      ((congrArg (move Z.obj (unit_level hg W)) (f.hom.map_base W)).trans
        (Z.obj.structureMap_base _ _ _ _))))
    (fun W W' h y b => (he _).injective (by
      refine (ofUnit_map he hg f _).trans ((congrArg (move Z.obj (unit_level hg W'))
        (f.hom.map_structureMap W W' h (y, OnePoint.some b))).trans ?_)
      refine Eq.trans ?_ (congrArg ((pushRight Z h b).hom.map _) (ofUnit_map he hg f y)).symm
      exact move_structureMap Z.obj (unit_level hg W) (unit_level hg W') _ _ _ _ (point 0 b)
        (hg b.1).symm))

/-- The maps of `Y` to the restriction of `Z` are the `y ↦ F (1 ∧ y)` for unique `F : S ∧ Y ⟶ Z`. -/
theorem IsUniversal.existsUnique_unit (hp : p.IsUniversal) (he : Represents e)
    (hg : ∀ w, g w = toLp 2 (0, w)) (f : Y ⟶ (Spectrum.pullback g).obj Z) :
    ∃! F : S ⟶ Z, ∀ W y, F.hom.map _ (p.map _ W e y) =
      move Z.obj (unit_level hg W) (f.hom.map W y) :=
  ⟨hp.lift (unitPairing he hg f), fun _ y => (hp.lift_map _ e y).trans (ofUnit_map he hg f y),
    fun _ hF => hom_ext_unit hp he fun W y => (hF W y).trans
      ((hp.lift_map _ e y).trans (ofUnit_map he hg f y)).symm⟩

variable [∀ W, UCompactlyGeneratedSpace.{u} (Y.obj.space W)]

/-- The map `y ↦ 1 ∧ y`, for a spectrum `Y` of compactly generated spaces. -/
def unitHom (hg : ∀ w, g w = toLp 2 (0, w)) (p : ExternalPairing E.obj Y.obj S.obj)
    (e : E.obj.space (zeroLevel U)) : Y ⟶ (Spectrum.pullback g).obj S :=
  ObjectProperty.homMk
    { map := fun W => ⟨fun y => move S.obj (unit_level hg W).symm (p.map _ W e y),
        continuous_from_uCompactlyGeneratedSpace _ fun K k =>
          (continuous_move S.obj (unit_level hg W).symm).comp
            (p.continuous_comp _ W K (.const K e) k)⟩
      map_base := fun W => (congrArg (move S.obj (unit_level hg W).symm)
        (p.map_base_right _ W e)).trans (S.obj.structureMap_base _ _ _ _)
      map_structureMap := fun W W' h q => by
        obtain ⟨y, b⟩ := q
        induction b using OnePoint.rec with
        | infty =>
          refine (congrArg (fun y => move S.obj (unit_level hg W').symm (p.map _ W' e y))
            (Y.obj.structureMap_infty W W' h y)).trans ?_
          exact (congrArg (move S.obj (unit_level hg W').symm) (p.map_base_right _ W' e)).trans
            ((S.obj.structureMap_base _ _ _ _).trans (S.obj.structureMap_infty _ _ _ _).symm)
        | coe b =>
          exact (congrArg (move S.obj (unit_level hg W').symm) (p.map_right h e y b)).trans
            (move_structureMap S.obj (unit_level hg W).symm (unit_level hg W').symm _ _ _
              (point 0 b) _ (hg b.1)) }

variable {f : WithLp 2 (U × U') →ₗᵢ[ℝ] U'}

theorem snd_level (hg : ∀ w, g w = toLp 2 (0, w)) (h : Function.LeftInverse f g)
    (W : (univ : IndexingSet U')) : W.1 = (mapIsometry f (level (zeroLevel U) W)).1 :=
  (eq_map_map h W).trans (mapIsometry_congr f (unit_level hg W))

/-- The sphere spectrum over the zero space is a unit: `S ∧ Y` is `Y`, by `1 ∧ y ↦ y`. -/
theorem IsUniversal.exists_unit (hp : p.IsUniversal) (he : Represents e)
    (hg : ∀ w, g w = toLp 2 (0, w)) (h : Function.LeftInverse f g) (h' : Function.LeftInverse g f) :
    ∃ i : S ≅ (Spectrum.pullback f).obj Y, ∀ W y, i.hom.hom.map _ (p.map _ W e y) =
      move Y.obj (snd_level hg h W) y := by
  obtain ⟨T, hT, -⟩ := hp.existsUnique_unit (Z := (Spectrum.pullback f).obj Y) he hg (moveHom Y h)
  have hT' : ∀ W y, T.hom.map _ (p.map _ W e y) = move Y.obj (snd_level hg h W) y := fun W y =>
    (hT W y).trans ((move_pullback f Y (unit_level hg W) _).trans
      (move_move Y.obj (eq_map_map h W) _ y))
  have h₁ : T ≫ (Spectrum.pullback f).map (unitHom hg p e) = moveHom S h' :=
    hom_ext_unit hp he fun W y => by
      refine (congrArg ((unitHom hg p e).hom.map _) (hT' W y)).trans ?_
      refine (hom_move (unitHom hg p e) (snd_level hg h W) y).trans ?_
      exact move_move S.obj (unit_level hg W).symm _ (p.map _ W e y)
  have h₂ : unitHom hg p e ≫ (Spectrum.pullback g).map T = moveHom Y h :=
    ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun W => ContinuousMap.ext fun y => by
      refine (hom_move T (unit_level hg W).symm (p.map _ W e y)).trans ?_
      refine (congrArg (move Y.obj (mapIsometry_congr f (unit_level hg W).symm)) (hT' W y)).trans ?_
      exact move_move Y.obj (snd_level hg h W) _ y))
  obtain ⟨i, hi⟩ := exists_iso_of_inverse h' h T _ h₁ h₂
  exact ⟨i, fun W y => hi ▸ hT' W y⟩

end Unit

end ExternalPairing

end CoordinateFree

end
