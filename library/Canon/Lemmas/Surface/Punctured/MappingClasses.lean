/-
The mapping classes of a punctured surface are those of the closed surface with marked points.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.HomeomorphOpens
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PlanarChartLocalSign
import Canon.Lemmas.Surface.Punctured.ExtendIsotopy
import Canon.Lemmas.Surface.PuncturedType
import Canon.Surface.Homeotopy

/-!
# Mapping classes of a punctured surface

Let `ι : S → Sbar` present `S` as the closed surface `Sbar` with finitely many points removed.  A
homeomorphism of `Sbar` that keeps the set of these points preserves the orientation exactly when
its restriction to `S` does.  So restriction is an isomorphism from the mapping class group of
`Sbar` with these points marked onto the mapping class group of `S`.  No orientation or smooth
structure of one surface is asked to restrict to that of the other.

## Main results

* `Surface.IsPuncturedSurface.homeomorphPreserves_iff`: orientation.
* `Surface.IsPuncturedSurface.exists_mulEquiv_homeoMod`: the isomorphism.
-/

open Set Topology TopologicalSpace Module
open scoped Manifold unitInterval

noncomputable section

namespace Manifold.Orientation

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) 1 M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M'] [IsManifold (𝓡 2) 1 M']
  {o : Orientation (𝓡 2) M} {o' : Orientation (𝓡 2) M'} {h : M ≃ₜ M'}

/-- The opposite orientation has the opposite sign at every point. -/
theorem sign_neg_eq (o : Orientation (𝓡 2) M)
    (ω : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (x : M) :
    (-o).sign ω x = -o.sign ω x := by
  classical
  have hne := Module.Ray.ne_neg_self ω
  have key : ∀ w, (if -w = ω then 1 else -1 : ℝ) = -(if w = ω then 1 else -1) := fun w => by
    rcases _root_.Orientation.eq_or_eq_neg w ω (Fintype.card_fin _) with rfl | rfl
    · rw [if_pos rfl, if_neg fun e => hne e.symm]
    · rw [if_pos (_root_.Orientation.neg_neg_eq _), if_neg fun e => hne e.symm]
      norm_num
  exact key (o.toFun x)

/-- A homeomorphism of connected oriented surfaces preserves the orientation or carries it to the
opposite one. -/
theorem homeomorphPreserves_or_opposite [PreconnectedSpace M] (o : Orientation (𝓡 2) M)
    (o' : Orientation (𝓡 2) M') (h : M ≃ₜ M') :
    o.HomeomorphPreserves o' h ∨ o.HomeomorphPreserves (-o') h := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact .inl fun x => isEmptyElim x
  let ω := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  have hc := fun x => localSign_planarChart_mul_sign_eq o o' h ω x x₀
  rcases sign_unit_mul (Complex.localSign_eq_one_or (planarChart (𝓡 2) (h x₀) ∘ h ∘
    (planarChart (𝓡 2) x₀).symm) (planarChart (𝓡 2) x₀ x₀)) (sign_unit_mul
      (o.sign_eq_one_or ω x₀) (o'.sign_eq_one_or ω (h x₀))) with h₀ | h₀
  · refine .inl (homeomorphPreserves_of_localSign_eq ω fun x => ?_)
    have h1 := (hc x).trans h₀
    rcases sign_unit_mul (o.sign_eq_one_or ω x) (o'.sign_eq_one_or ω (h x)) with h2 | h2 <;>
      rw [h2] at h1 ⊢ <;> linarith
  · refine .inr (homeomorphPreserves_of_localSign_eq ω fun x => ?_)
    have h1 := (hc x).trans h₀
    rw [sign_neg_eq, mul_neg]
    rcases sign_unit_mul (o.sign_eq_one_or ω x) (o'.sign_eq_one_or ω (h x)) with h2 | h2 <;>
      rw [h2] at h1 ⊢ <;> linarith

/-- No homeomorphism of non-empty surfaces does both. -/
theorem HomeomorphPreserves.not_opposite [Nonempty M] (hh : o.HomeomorphPreserves o' h) :
    ¬ o.HomeomorphPreserves (-o') h := fun hn => by
  obtain ⟨x⟩ := ‹Nonempty M›
  let ω := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  have h1 := (localSign_planarChart_eq hh ω x).symm.trans (localSign_planarChart_eq hn ω x)
  rw [sign_neg_eq] at h1
  rcases sign_unit_mul (o.sign_eq_one_or ω x) (o'.sign_eq_one_or ω (h x)) with h2 | h2 <;>
    linarith

/-- A homeomorphism which preserves two orientations preserves the opposite ones. -/
theorem HomeomorphPreserves.opposite (hh : o.HomeomorphPreserves o' h) :
    (-o).HomeomorphPreserves (-o') h := by
  rw [homeomorphPreserves_iff_forall_exists_chart] at hh ⊢
  intro x hx
  obtain ⟨A, U, G, hA, hrest⟩ := hh x hx
  exact ⟨A, U, G, (PreservesAt.reindex_map_neg A A.finrank_eq (o.toFun x)).trans
    (congrArg Neg.neg hA), hrest⟩

/-- Let homeomorphisms of two surfaces correspond under a homeomorphism of the surfaces, connected
ones.  If the first preserves the orientation, so does the second. -/
theorem HomeomorphPreserves.of_conj [PreconnectedSpace M] {f : M ≃ₜ M} {F : M' ≃ₜ M'}
    (hf : o.HomeomorphPreserves o f) (h : M ≃ₜ M') (o' : Orientation (𝓡 2) M')
    (hF : ∀ x, F (h x) = h (f x)) : o'.HomeomorphPreserves o' F := by
  have key : ∀ o'' : Orientation (𝓡 2) M', o.HomeomorphPreserves o'' h →
      o''.HomeomorphPreserves o'' F := fun o'' hh => by
    have h1 := (hh.symm_of_isInteriorPoint fun _ _ =>
      BoundarylessManifold.isInteriorPoint).trans_of_isInteriorPoint
        (hf.trans_of_isInteriorPoint hh fun _ _ => BoundarylessManifold.isInteriorPoint)
        fun _ _ => BoundarylessManifold.isInteriorPoint
    rwa [show h.symm.trans (f.trans h) = F from Homeomorph.ext fun y => by
      simp [← hF]] at h1
  refine (homeomorphPreserves_or_opposite o o' h).elim (key o') fun hh => ?_
  simpa only [Orientation.neg_neg] using (key _ hh).opposite

end Manifold.Orientation

namespace Surface.IsPuncturedSurface

variable {S Sbar : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) 1 Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **Orientation over the punctures**: a homeomorphism of the closed surface which restricts to
the punctured surface preserves the orientation exactly when its restriction does. -/
theorem homeomorphPreserves_iff (h : IsPuncturedSurface ι g n) (o : Manifold.Orientation (𝓡 2) S)
    (ob : Manifold.Orientation (𝓡 2) Sbar) {f : S ≃ₜ S} {F : Sbar ≃ₜ Sbar}
    (hF : ∀ x, F (ι x) = ι (f x)) : ob.HomeomorphPreserves ob F ↔ o.HomeomorphPreserves o f := by
  have := h.1.connectedSpace
  have := h.isOfType.connectedSpace
  let U : Opens Sbar := ⟨range ι, h.2.1.isOpen_range⟩
  let k : S ≃ₜ U := h.2.1.toHomeomorph
  have : ConnectedSpace U := k.surjective.connectedSpace k.continuous
  let FU : U ≃ₜ U := F.subtype fun y =>
    (apply_mem_range_iff (f := f.toEquiv) (F := F.toEquiv) hF).symm
  have hFU : ∀ y : U, (FU y : Sbar) = F y := fun _ => rfl
  have hk : ∀ x, FU (k x) = k (f x) := fun x => Subtype.ext (hF x)
  constructor
  · intro hp
    refine (hp.restrictOpens (U := U) (V := U) hFU).of_conj k.symm o fun u => ?_
    rw [k.eq_symm_apply, ← hk, k.apply_symm_apply]
  · intro hp
    have hU := hp.of_conj k (ob.restrictOpens U) hk
    refine (Manifold.Orientation.homeomorphPreserves_or_opposite ob ob F).resolve_right fun hn =>
      hU.not_opposite ?_
    exact hn.restrictOpens (U := U) (V := U) hFU

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  [IsManifold (𝓡 2) 1 Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- A homeomorphism that keeps the set of punctures keeps the punctured surface. -/
theorem apply_mem_range_iff_of_preserving {F : Sbar ≃ₜ Sbar}
    (hF : F ∈ Homeomorph.preserving (range ι)ᶜ) (y : Sbar) : F y ∈ range ι ↔ y ∈ range ι := by
  have hP : F '' (range ι)ᶜ = (range ι)ᶜ := hF
  rw [← not_iff_not, ← mem_compl_iff, ← mem_compl_iff, ← hP, F.injective.mem_set_image, hP]

/-- A homeomorphism of the closed surface is in the group with the punctures as marked points
exactly when it extends one in the group of the punctured surface. -/
theorem mem_homeoGroup_iff (h : IsPuncturedSurface ι g n) (o : Manifold.Orientation (𝓡 2) S)
    (ob : Manifold.Orientation (𝓡 2) Sbar) {f : S ≃ₜ S} {F : Sbar ≃ₜ Sbar}
    (hF : ∀ x, F (ι x) = ι (f x)) :
    F ∈ homeoGroup ob (range ι)ᶜ ↔ f ∈ homeoGroup o (∅ : Set S) := by
  refine ⟨fun hm => ⟨(h.homeomorphPreserves_iff o ob hF).1 hm.1, fun x hx => ?_, image_empty _⟩,
    fun hm => ⟨(h.homeomorphPreserves_iff o ob hF).2 hm.1, fun x hx => ?_, ?_⟩⟩
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  · show F '' _ = _
    rw [image_compl_eq F.bijective, ← range_comp, show F ∘ ι = ι ∘ f from funext hF,
      f.surjective.range_comp]

/-- Homeomorphisms of the closed surface are isotopic relative to the set of punctures exactly
when their restrictions to the punctured surface are isotopic. -/
theorem isotopicThrough_iff (h : IsPuncturedSurface ι g n) (o : Manifold.Orientation (𝓡 2) S)
    (ob : Manifold.Orientation (𝓡 2) Sbar) {f f' : S ≃ₜ S} {F F' : Sbar ≃ₜ Sbar}
    (hF : ∀ x, F (ι x) = ι (f x)) (hF' : ∀ x, F' (ι x) = ι (f' x)) :
    Homeomorph.IsotopicThrough (homeoGroup ob (range ι)ᶜ) F F' ↔
      Homeomorph.IsotopicThrough (homeoGroup o (∅ : Set S)) f f' := by
  have := h.1.t2Space
  constructor <;> intro hi <;> obtain ⟨K, h0, h1, hK⟩ := Homeomorph.isotopicThrough_iff.1 hi <;>
    choose G hG hGK using hK
  · obtain ⟨φ, hφ, hφG⟩ := h.exists_isotopy_restricting
      (K.continuous.congr fun p => (hGK p.1 p.2).symm)
      fun t => apply_mem_range_iff_of_preserving (hG t).2.2
    refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => φ p.1 p.2, hφ⟩, fun x => ?_, fun x => ?_,
      fun t => ⟨φ t, (h.mem_homeoGroup_iff o ob (hφG t)).1 (hG t), fun _ => rfl⟩⟩
    · exact h.2.1.injective ((hφG 0 x).symm.trans ((hGK 0 _).trans ((h0 _).trans (hF x))))
    · exact h.2.1.injective ((hφG 1 x).symm.trans ((hGK 1 _).trans ((h1 _).trans (hF' x))))
  · obtain ⟨φ, hφ, φ0, hφG, -⟩ := h.exists_isotopy_extending (F := F)
      (K.continuous.congr fun p => (hGK p.1 p.2).symm)
      fun x => (hF x).trans (congrArg ι ((hGK 0 x).trans (h0 x)).symm)
    refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => φ p.1 p.2, hφ⟩,
      fun x => congrArg (fun k : Sbar ≃ₜ Sbar => k x) φ0,
      congrFun (Continuous.ext_on h.dense_range (φ 1).continuous F'.continuous ?_),
      fun t => ⟨φ t, (h.mem_homeoGroup_iff o ob (hφG t)).2 (hG t), fun _ => rfl⟩⟩
    rintro _ ⟨x, rfl⟩
    exact (hφG 1 x).trans ((congrArg ι ((hGK 1 x).trans (h1 x))).trans (hF' x).symm)

/-- **Mapping classes of a punctured surface**: restriction is an isomorphism from the mapping
class group of the closed surface with the punctures as marked points onto that of the punctured
surface. -/
theorem exists_mulEquiv_homeoMod (h : IsPuncturedSurface ι g n)
    (o : Manifold.Orientation (𝓡 2) S) (ob : Manifold.Orientation (𝓡 2) Sbar) :
    ∃ e : HomeoMod ob (range ι)ᶜ ≃* HomeoMod o (∅ : Set S),
      ∀ (F : homeoGroup ob (range ι)ᶜ) (f : homeoGroup o (∅ : Set S)),
        (∀ x, (F : Sbar ≃ₜ Sbar) (ι x) = ι ((f : S ≃ₜ S) x)) →
          e (HomeoMod.mk F) = HomeoMod.mk f := by
  have hex : ∀ f : homeoGroup o (∅ : Set S), ∃ F : homeoGroup ob (range ι)ᶜ,
      ∀ x, (F : Sbar ≃ₜ Sbar) (ι x) = ι ((f : S ≃ₜ S) x) := fun f => by
    obtain ⟨F, hF⟩ := h.exists_homeomorph_extending (f : S ≃ₜ S)
    exact ⟨⟨F, (h.mem_homeoGroup_iff o ob hF).2 f.2⟩, hF⟩
  choose E hE using hex
  have := h.1.t2Space
  have hEF : ∀ (F : homeoGroup ob (range ι)ᶜ) (f : homeoGroup o (∅ : Set S)),
      (∀ x, (F : Sbar ≃ₜ Sbar) (ι x) = ι ((f : S ≃ₜ S) x)) → E f = F := fun F f hF =>
    Subtype.ext (Homeomorph.ext (congrFun (Continuous.ext_on h.dense_range
      (E f : Sbar ≃ₜ Sbar).continuous (F : Sbar ≃ₜ Sbar).continuous (by
        rintro _ ⟨x, rfl⟩
        exact (hE f x).trans (hF x).symm))))
  let Φ : homeoGroup o (∅ : Set S) →* homeoGroup ob (range ι)ᶜ := MonoidHom.mk' E fun f f' =>
    hEF _ _ fun x => (congrArg (E f : Sbar ≃ₜ Sbar) (hE f' x)).trans (hE f _)
  have hiso : ∀ f f', Homeomorph.IsotopicThrough (homeoGroup ob (range ι)ᶜ) (E f : Sbar ≃ₜ Sbar)
      (E f') ↔ Homeomorph.IsotopicThrough (homeoGroup o (∅ : Set S)) (f : S ≃ₜ S) f' :=
    fun f f' => h.isotopicThrough_iff o ob (hE f) (hE f')
  let φ : HomeoMod o (∅ : Set S) →* HomeoMod ob (range ι)ᶜ := QuotientGroup.map _ _ Φ fun f hf =>
    Homeomorph.mem_isotopicToOne.2 <| by
      have := (hiso f 1).2 hf
      rwa [show E 1 = 1 from Φ.map_one] at this
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨f⟩ ⟨f'⟩ hff'
      exact HomeoMod.mk_eq_mk_iff.2 ((hiso f f').1 (HomeoMod.mk_eq_mk_iff.1 hff'))
    · rintro ⟨F⟩
      obtain ⟨f, -, hf⟩ := h.exists_isotopy_restricting (G := fun _ => (F : Sbar ≃ₜ Sbar))
        ((F : Sbar ≃ₜ Sbar).continuous.comp continuous_snd)
        fun _ => apply_mem_range_iff_of_preserving F.2.2.2
      exact ⟨HomeoMod.mk ⟨f 0, (h.mem_homeoGroup_iff o ob (hf 0)).1 F.2⟩,
        congrArg HomeoMod.mk (hEF F ⟨f 0, _⟩ (hf 0))⟩
  refine ⟨(MulEquiv.ofBijective φ hφ).symm, fun F f hF => ?_⟩
  exact (MulEquiv.symm_apply_eq _).2 (congrArg HomeoMod.mk (hEF F f hF)).symm

end Surface.IsPuncturedSurface
