import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.DerivedGeometry.SmoothPointLifts
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorPoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FramedSlice
import Canon.Lemmas.SatakeTheory.Unique.Values.JetArcs

/-!
# Points of prestacks over that of bundles with a frame on a disc

A point of a prestack over the stack of bundles on a curve may come with a point of the curve and a
frame of its bundle on the disc at this point.  Maps of such points may keep the frames to a finite
order only.

## Main definitions

* `SatakeTheory.HeckeSlices.FramedPoint`, `FramedPoint.Hom`: the points and their maps.
* `SatakeTheory.HeckeSlices.FramedPoint.IsVersal`: points that lift along thickenings.

## Main results

* `SatakeTheory.HeckeSlices.DiscFrame.exists_twist`: frames differ by arcs of the group.
* `SatakeTheory.HeckeSlices.FramedPoint.exists_jets`: points with frames to a finite order.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor HopfAlgebra
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData DerivedGeometry
open SatakeTheory.OneLabel
open scoped TensorProduct

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)

/-- The disc to a finite order. -/
def jetι (N : ℕ) (A : CommAlgCat.{u} k) :
    specOver (.of k (PowerSeries (A : Type u) ⧸ Ideal.span {(PowerSeries.X : PowerSeries A) ^ N})) ⟶
      discOver k A :=
  algHomEquivSpec (Ideal.Quotient.mkₐ k _)

variable {B : ClassicalPrestack k}
  (π : B.toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory)

/-- A point of a prestack over the stack of bundles, with a point of the curve and a frame of its
bundle on the disc. -/
structure FramedPoint where
  /-- The point of the prestack. -/
  point : B.obj
  /-- The point of the curve. -/
  position : specOver (BunPoint.algebra (π.obj point)) ⟶ X
  le_preimage : ⊤ ≤ position.left ⁻¹ᵁ V
  /-- The frame. -/
  frame : DiscFrame hV hs le_preimage (BunPoint.torsor (π.obj point))

namespace FramedPoint

variable {hV hs π}

/-- A map of points keeps the points of the curve, and the frames to finite order. -/
structure Hom (N : ℕ) (a b : FramedPoint hV hs π) where
  /-- The map of points of the prestack. -/
  hom : a.point ⟶ b.point
  position_comp : algHomEquivSpec (BunPoint.Hom.map (π.map hom)).hom ≫ a.position = b.position
  frame_comp : jetι N _ ≫ b.frame.hom ≫ (BunPoint.Hom.torsor (π.map hom)).hom =
    jetι N _ ≫ discOverMap (BunPoint.Hom.map (π.map hom)) ≫ a.frame.hom

/-- **Versal points**: maps to thickenings lift, where the frames are kept to a finite order. -/
def IsVersal (N : ℕ) (a : FramedPoint hV hs π) : Prop :=
  ∀ ⦃t t₀ : FramedPoint hV hs π⦄ (p : Hom N t t₀), Function.Surjective (B.p.map p.hom).hom →
    (∀ x y, (B.p.map p.hom).hom x = 0 → (B.p.map p.hom).hom y = 0 → x * y = 0) →
    ∀ f : Hom N a t₀, ∃ g : Hom N a t, g.hom ≫ p.hom = f.hom

end FramedPoint

/-- A composite lies in an open if the second map does. -/
theorem top_le_preimage_comp {S : Scheme.{u}} {X Y Z : Over S} {V : X.left.Opens} {q : Y ⟶ X}
    (h : ⊤ ≤ q.left ⁻¹ᵁ V) (f : Z ⟶ Y) : ⊤ ≤ (f ≫ q).left ⁻¹ᵁ V :=
  fun p _ ↦ h (trivial : f.left p ∈ (⊤ : Y.left.Opens))

section Jets

variable {A C : CommAlgCat.{u} k} {N : ℕ}

/-- An arc of the group as a map of the disc. -/
def arcMap (g : ArcGroup k H A) : discOver k A ⟶ hopfGroup k H :=
  algHomEquivSpec g.val.ofConv

omit [IsAlgClosed k] in
theorem discOverMap_arcMap (f : A ⟶ C) (g : ArcGroup k H A) :
    discOverMap f ≫ arcMap g = arcMap (pointsMap k H (PowerSeries.mapAlgHom f.hom) g) :=
  (algHomEquivSpec_comp _ _).symm

omit [IsAlgClosed k] in
theorem arcMap_surjective : Function.Surjective (arcMap (H := H) (A := A)) := fun g ↦ by
  obtain ⟨φ, hφ⟩ := algHomEquivSpec.surjective g
  exact ⟨Points.ofAlgHom k H φ, (congrArg algHomEquivSpec (AlgHom.ext fun _ ↦ rfl)).trans hφ⟩

omit [IsAlgClosed k] in
/-- All maps of the disc agree to order zero. -/
theorem jetι_zero_comp {Y : Over (Spec (.of k))} (f g : discOver k A ⟶ Y) :
    jetι 0 A ≫ f = jetι 0 A ≫ g := by
  have : Subsingleton (PowerSeries (A : Type u) ⧸
      Ideal.span {(PowerSeries.X : PowerSeries A) ^ 0}) := by
    rw [pow_zero, Ideal.span_singleton_one]
    infer_instance
  have h : IsEmpty (PrimeSpectrum (PowerSeries (A : Type u) ⧸
      Ideal.span {(PowerSeries.X : PowerSeries A) ^ 0})) := inferInstance
  exact Over.OverMorphism.ext ((@isInitialOfIsEmpty (Spec (.of _)) h).hom_ext _ _)

omit [IsAlgClosed k] in
/-- Arcs agree to finite order if their coefficients do. -/
theorem jetι_arcMap_eq_iff {g g' : ArcGroup k H A} : jetι N A ≫ arcMap g = jetι N A ≫ arcMap g' ↔
    ∀ a, ∀ n < N, PowerSeries.coeff n (g.val.ofConv a) =
      PowerSeries.coeff n (g'.val.ofConv a) := by
  have h (g : ArcGroup k H A) : jetι N A ≫ arcMap g =
      algHomEquivSpec ((Ideal.Quotient.mkₐ k _).comp g.val.ofConv) :=
    (algHomEquivSpec_comp _ _).symm
  rw [h, h, algHomEquivSpec.injective.eq_iff]
  refine ⟨fun e a ↦ ?_, fun e ↦ AlgHom.ext fun a ↦ ?_⟩
  · have h1 := (Ideal.Quotient.eq.1 (AlgHom.congr_fun e a))
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at h1
    exact fun n hn ↦ sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h1 n hn))
  · refine Ideal.Quotient.eq.2 ?_
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    exact fun n hn ↦ (map_sub _ _ _).trans (sub_eq_zero.2 (e a n hn))

omit [IsAlgClosed k] in
/-- Arcs with the same value on a point of a torsor agree. -/
theorem jetι_arcMap_of_act {Y : Over (Spec (.of k))} (P : SchemeTorsor (hopfGroup k H) Y)
    {σ : discOver k A ⟶ P.tot} {g g' : ArcGroup k H A}
    (h : jetι N A ≫ lift σ (arcMap g) ≫ P.act = jetι N A ≫ lift σ (arcMap g') ≫ P.act) :
    jetι N A ≫ arcMap g = jetι N A ≫ arcMap g' := by
  rw [comp_lift_assoc, comp_lift_assoc] at h
  exact (P.existsUnique_act (jetι N A ≫ σ) _ (act_lift_proj _ _ _).symm).unique rfl h.symm

omit [IsAlgClosed k] in
/-- The jet of an arc comes from the universal one. -/
theorem exists_jet (g : ArcGroup k H A) : ∃ φ : JetAlgebra k H N →ₐ[k] A, ∀ a, ∀ n < N,
    φ (JetAlgebra.coordinate a n) = PowerSeries.coeff n (g.val.ofConv a) := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_map_comp_universalJet (m := N)
    ((TruncatedDisc.ofSeries.restrictScalars k).comp g.val.ofConv)
  refine ⟨φ, fun a n hn ↦ ?_⟩
  have h := congrArg (TruncatedDisc.coeff n) (AlgHom.congr_fun hφ a)
  rw [AlgHom.comp_apply, TruncatedDisc.coeff_map _ hn, coeff_universalJet hn] at h
  exact h.trans (TruncatedDisc.coeff_ofSeries hn _)

variable {Y : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor (hopfGroup k H) Y}
  {Q T T₀ : Over (Spec (CommRingCat.of k))} {D D₀ : CommAlgCat.{u} k}

omit [IsAlgClosed k] in
/-- Changes of a frame along maps of the parameters. -/
theorem discOverMap_twist (f : A ⟶ C) (φ : C ⟶ D) {σ : discOver k A ⟶ P.tot} (g : ArcGroup k H C) :
    discOverMap φ ≫ lift (discOverMap f ≫ σ) (arcMap g) ≫ P.act =
      lift (discOverMap (f ≫ φ) ≫ σ) (arcMap (pointsMap k H (PowerSeries.mapAlgHom φ.hom) g)) ≫
        P.act := by
  rw [comp_lift_assoc, discOverMap_arcMap, discOverMap_comp, Category.assoc]

omit [IsAlgClosed k] in
/-- Changes of a frame agree to finite order if the arcs do. -/
theorem jetι_twist_eq {φn : A ⟶ C} {φg : A ⟶ D} {ψ : C ⟶ D} (hφ : φn ≫ ψ = φg)
    {σ : discOver k A ⟶ P.tot} {u : ArcGroup k H C} {v : ArcGroup k H D}
    (h : jetι N D ≫ arcMap v =
      jetι N D ≫ arcMap (pointsMap k H (PowerSeries.mapAlgHom ψ.hom) u)) :
    jetι N D ≫ lift (discOverMap φg ≫ σ) (arcMap v) ≫ P.act =
      jetι N D ≫ discOverMap ψ ≫ lift (discOverMap φn ≫ σ) (arcMap u) ≫ P.act := by
  rw [discOverMap_twist, comp_lift_assoc, h, hφ, ← comp_lift_assoc]

omit [IsAlgClosed k] in
/-- The arcs by which a frame is changed in two ways agree to finite order. -/
theorem jetι_arcMap_eq {n : Q ⟶ P.tot} {g : T ⟶ P.tot} {p : T₀ ⟶ T} {f : T₀ ⟶ Q}
    (h : f ≫ n = p ≫ g) {φn : A ⟶ C} {φg : A ⟶ D} {φp : D ⟶ D₀} {φf : C ⟶ D₀}
    (hφ : φn ≫ φf = φg ≫ φp) {σ : discOver k A ⟶ P.tot} {τ : discOver k C ⟶ Q}
    {τ' : discOver k D ⟶ T} {τ₀ : discOver k D₀ ⟶ T₀} {u : ArcGroup k H C} {v : ArcGroup k H D}
    (hu : τ ≫ n = lift (discOverMap φn ≫ σ) (arcMap u) ≫ P.act)
    (hv : τ' ≫ g = lift (discOverMap φg ≫ σ) (arcMap v) ≫ P.act)
    (hf : jetι N D₀ ≫ τ₀ ≫ f = jetι N D₀ ≫ discOverMap φf ≫ τ)
    (hp : jetι N D₀ ≫ τ₀ ≫ p = jetι N D₀ ≫ discOverMap φp ≫ τ') :
    jetι N D₀ ≫ arcMap (pointsMap k H (PowerSeries.mapAlgHom φf.hom) u) =
      jetι N D₀ ≫ arcMap (pointsMap k H (PowerSeries.mapAlgHom φp.hom) v) := by
  refine jetι_arcMap_of_act P (σ := discOverMap (φn ≫ φf) ≫ σ) ?_
  rw [← discOverMap_twist, hφ, ← discOverMap_twist, ← hu, ← hv]
  have h1 := congrArg (· ≫ n) hf
  have h2 := congrArg (· ≫ g) hp
  simp only [Category.assoc] at h1 h2
  rw [← h1, ← h2, h]

end Jets

section Twist

variable {hV hs} {A C : CommAlgCat.{u} k} {φ : A ⟶ C}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver A)}
  {Q : SchemeTorsor (hopfGroup k H) (X ⊗ specOver C)} (m : MapOver (X ◁ algHomEquivSpec φ.hom) Q P)
  {q : specOver A ⟶ X} {hq : ⊤ ≤ q.left ⁻¹ᵁ V} (σ : DiscFrame hV hs hq P)
  {q' : specOver C ⟶ X} (hq' : ⊤ ≤ q'.left ⁻¹ᵁ V) (h : algHomEquivSpec φ.hom ≫ q = q')

include h in
theorem DiscFrame.comp_proj : (discOverMap φ ≫ σ.hom) ≫ P.proj =
    seriesDisc hV hs hq' ≫ X ◁ algHomEquivSpec φ.hom := by
  rw [Category.assoc, σ.hom_proj, seriesDisc_comp hV hs hq hq' φ h]

omit σ in
/-- A frame from a map to another bundle. -/
def DiscFrame.ofMap (τ : discOver k C ⟶ P.tot)
    (e : τ ≫ P.proj = seriesDisc hV hs hq' ≫ X ◁ algHomEquivSpec φ.hom) :
    DiscFrame hV hs hq' Q where
  hom := m.isPullback.lift τ (seriesDisc hV hs hq') e
  hom_proj := IsPullback.lift_snd _ _ _ _

/-- **A frame over a larger algebra**, changed by an arc. -/
def DiscFrame.twist (g : ArcGroup k H C) : DiscFrame hV hs hq' Q :=
  .ofMap m hq' (lift (discOverMap φ ≫ σ.hom) (arcMap g) ≫ P.act)
    (by rw [act_lift_proj, σ.comp_proj hq' h])

theorem DiscFrame.twist_hom (g : ArcGroup k H C) : (σ.twist m hq' h g).hom ≫ m.hom =
    lift (discOverMap φ ≫ σ.hom) (arcMap g) ≫ P.act :=
  IsPullback.lift_fst _ _ _ _

include h in
/-- Each frame over a larger algebra is a changed one. -/
theorem DiscFrame.exists_twist (τ : DiscFrame hV hs hq' Q) : ∃ g : ArcGroup k H C,
    τ.hom ≫ m.hom = lift (discOverMap φ ≫ σ.hom) (arcMap g) ≫ P.act := by
  obtain ⟨g, hg, -⟩ := P.existsUnique_act (discOverMap φ ≫ σ.hom) (τ.hom ≫ m.hom)
    (by rw [σ.comp_proj hq' h, Category.assoc, m.isPullback.w, ← Category.assoc, τ.hom_proj])
  obtain ⟨g, rfl⟩ := arcMap_surjective g
  exact ⟨g, hg.symm⟩

omit hq' h in
/-- A map of torsors keeps frames to finite order if a composite does. -/
theorem DiscFrame.jetι_comp_hom {N : ℕ} {hq' : ⊤ ≤ q'.left ⁻¹ᵁ V} {D : CommAlgCat.{u} k}
    {ψ : C ⟶ D} {T : SchemeTorsor (hopfGroup k H) (X ⊗ specOver D)}
    (l : MapOver (X ◁ algHomEquivSpec ψ.hom) T Q) {q'' : specOver D ⟶ X}
    {hq'' : ⊤ ≤ q''.left ⁻¹ᵁ V} (τ : DiscFrame hV hs hq' Q) (τ' : DiscFrame hV hs hq'' T)
    (hψ : algHomEquivSpec ψ.hom ≫ q' = q'')
    (h : jetι N D ≫ τ'.hom ≫ l.hom ≫ m.hom = jetι N D ≫ discOverMap ψ ≫ τ.hom ≫ m.hom) :
    jetι N D ≫ τ'.hom ≫ l.hom = jetι N D ≫ discOverMap ψ ≫ τ.hom := by
  refine m.isPullback.hom_ext (by simpa only [Category.assoc] using h) ?_
  have h1 := τ.comp_proj hq'' hψ
  simp only [Category.assoc] at h1 ⊢
  rw [h1, l.isPullback.w, ← Category.assoc τ'.hom, τ'.hom_proj]

end Twist

section Versal

variable {hV hs} {L : StackLine (bunStack X (hopfGroup k H))}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Points of the curve along composites. -/
theorem comp_position {a b c : (squareRootGerbe L).obj} (f : a ⟶ b) (g : b ⟶ c)
    (x : specOver a.point.algebra ⟶ X) : algHomEquivSpec (f ≫ g).point.map.hom ≫ x =
      algHomEquivSpec g.point.map.hom ≫ algHomEquivSpec f.point.map.hom ≫ x :=
  (congrArg (· ≫ x) (algHomEquivSpec_comp _ _)).trans (Category.assoc _ _ _)

/-- **A point with frames to finite order** from one without frames: the jets of the group change
the frame.  It is versal if the given point is, and maps lift to it. -/
theorem FramedPoint.exists_jets [Algebra.Smooth k H]
    (a : FramedPoint hV hs (squareRootGerbeProj L)) (N : ℕ) :
    ∃ (c : FramedPoint hV hs (squareRootGerbeProj L)) (n : a.point ⟶ c.point)
      (r : c.point ⟶ a.point), (a.IsVersal 0 → c.IsVersal N) ∧
        (∀ ⦃t⦄ (g : Hom 0 a t), ∃ f : Hom N c t, n ≫ f.hom = g.hom) ∧ n ≫ r = 𝟙 _ ∧
        ((squareRootGerbe L).p.map n).hom.toRingHom.Smooth ∧
          algHomEquivSpec n.point.map.hom ≫ a.position = c.position := by
  let R := a.point.point.algebra
  let J := JetAlgebra k H N
  obtain ⟨y, n, j, hj, hsm⟩ := (squareRootGerbe L).exists_tensorPoint a.point J
  have hq' : ⊤ ≤ (algHomEquivSpec n.point.map.hom ≫ a.position).left ⁻¹ᵁ V :=
    top_le_preimage_comp a.le_preimage _
  let c : FramedPoint hV hs (squareRootGerbeProj L) :=
    ⟨y, _, hq', a.frame.twist n.point.torsor hq' rfl (jetArc j)⟩
  obtain ⟨ε, -⟩ := exists_jet (k := k) (N := N) (A := .of k k) (1 : ArcGroup k H k)
  obtain ⟨γ, ⟨hγ, -⟩, -⟩ := hj (𝟙 _) ((Algebra.ofId k R).comp ε)
  obtain ⟨r, -, hr⟩ := (squareRootGerbe L).exists_factor n (𝟙 _) γ
    (((squareRootGerbe L).p.map_id _).trans hγ.symm)
  have key ⦃t⦄ (g : Hom 0 a t) : ∃ (f : Hom N c t) (h : ArcGroup k H t.point.point.algebra),
      n ≫ f.hom = g.hom ∧ t.frame.hom ≫ g.hom.point.torsor.hom =
        lift (discOverMap g.hom.point.map ≫ a.frame.hom) (arcMap h) ≫ a.point.point.torsor.act ∧
      ∀ b, ∀ i < N, ((squareRootGerbe L).p.map f.hom).hom (j (JetAlgebra.coordinate b i)) =
        PowerSeries.coeff i (h.val.ofConv b) := by
    obtain ⟨h, hh⟩ := a.frame.exists_twist g.hom.point.torsor t.le_preimage g.position_comp t.frame
    obtain ⟨φ, hφ⟩ := exists_jet (N := N) h
    obtain ⟨χ', ⟨hχ', hχφ⟩, -⟩ := hj ((squareRootGerbe L).p.map g.hom) φ
    obtain ⟨χ, hχ, hnχ⟩ := (squareRootGerbe L).exists_factor n g.hom χ' hχ'.symm
    have hjet (b) {i} (hi : i < N) : ((squareRootGerbe L).p.map χ).hom
        (j (JetAlgebra.coordinate b i)) = PowerSeries.coeff i (h.val.ofConv b) := by
      rw [hχ]
      exact (AlgHom.congr_fun hχφ (JetAlgebra.coordinate b i)).trans (hφ b i hi)
    have hpos : algHomEquivSpec (BunPoint.Hom.map ((squareRootGerbeProj L).map χ)).hom ≫
        c.position = t.position :=
      (comp_position n χ a.position).symm.trans (by rw [hnχ]; exact g.position_comp)
    refine ⟨⟨χ, hpos, DiscFrame.jetι_comp_hom n.point.torsor χ.point.torsor c.frame t.frame hpos
      ?_⟩, h, hnχ, hh, fun b i hi ↦ hjet b hi⟩
    have h1 : t.frame.hom ≫ χ.point.torsor.hom ≫ n.point.torsor.hom = _ :=
      (congrArg (fun m ↦ t.frame.hom ≫ m.point.torsor.hom) hnχ).trans hh
    have h2 := a.frame.twist_hom n.point.torsor hq' rfl (jetArc j)
    have h3 := jetι_twist_eq (N := N) (P := a.point.point.torsor) (σ := a.frame.hom)
      (congrArg (fun m ↦ m.point.map) hnχ) (u := jetArc j) (v := h)
      (jetι_arcMap_eq_iff.2 fun b i hi ↦ (hjet b hi).symm.trans
        (congrArg ((squareRootGerbe L).p.map χ).hom (coeff_jetArc j b hi)).symm)
    exact (congrArg (jetι N _ ≫ ·) h1).trans (h3.trans
      (congrArg (fun m ↦ jetι N _ ≫ discOverMap _ ≫ m) h2.symm))
  refine ⟨c, n, r, fun ha t t₀ p hp hp' f ↦ ?_, fun t g ↦ ?_, hr, hsm (JetAlgebra.smooth k H N),
    rfl⟩
  · let p₀ : FramedPoint.Hom 0 t t₀ := ⟨p.hom, p.position_comp, jetι_zero_comp _ _⟩
    let f₀ : FramedPoint.Hom 0 a t₀ :=
      ⟨n ≫ f.hom, (comp_position n f.hom a.position).trans f.position_comp, jetι_zero_comp _ _⟩
    obtain ⟨g, hg⟩ := ha p₀ hp hp' f₀
    replace hg : g.hom ≫ p.hom = n ≫ f.hom := hg
    obtain ⟨χ, h, hnχ, hh, hjet⟩ := key g
    refine ⟨χ, (squareRootGerbe L).hom_ext_of_factor n ?_
      (by rw [← Category.assoc, hnχ]; exact hg)⟩
    refine (hj ((squareRootGerbe L).p.map (n ≫ f.hom))
      (((squareRootGerbe L).p.map f.hom).hom.comp j)).unique ⟨?_, ?_⟩ ⟨?_, rfl⟩
    · rw [← Functor.map_comp, ← Category.assoc, hnχ, ← hg]
    · have h1 := jetι_arcMap_eq (N := N) (congrArg (fun m ↦ m.point.torsor.hom) hg.symm)
        (congrArg (fun m ↦ m.point.map) hg.symm) (σ := a.frame.hom) (τ := c.frame.hom)
        (τ' := t.frame.hom) (τ₀ := t₀.frame.hom)
        (a.frame.twist_hom n.point.torsor hq' rfl (jetArc j)) hh f.frame_comp p.frame_comp
      refine JetAlgebra.algHom_ext fun b i hi ↦ ?_
      rw [(squareRootGerbe L).p.map_comp]
      exact (congrArg ((squareRootGerbe L).p.map p.hom).hom (hjet b i hi)).trans
        ((jetι_arcMap_eq_iff.1 h1 b i hi).symm.trans
          (congrArg ((squareRootGerbe L).p.map f.hom).hom (coeff_jetArc j b hi)))
    · rw [← Functor.map_comp]
  · obtain ⟨f, -, hf, -⟩ := key g
    exact ⟨f, hf⟩

end Versal

end SatakeTheory.HeckeSlices

end
