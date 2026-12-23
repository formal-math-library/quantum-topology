import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.StableMappingClass.Trace.Family

/-!
# Traces do not depend on the realisation

A structured family is the graph of a bundle map on a family in some finite number of coordinates
near each parameter, and two such realisations differ by adding zero coordinates.  Their traces
along a path have the same graph over the points that the path carries to parameters over which
both realisations have the same graph.

## Main results

* `StableMappingClass.Trace.bundleGraph_traceMap_congr`
-/

open Bundle HigherBord CobordismProgram CobordismProgram.LongManifold Set

open scoped ContDiff Topology

noncomputable section

namespace StableMappingClass.Trace

variable {X : Type} {F : Type} {E : X → Type} {d l m r R : ℕ}
  {P : ℝ → (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ}
  {O : Set (ExtSimplex l)} {M : Set (Total r 1 l)} {M' : Set (Total R 1 l)}
  {f : verticalBundle M → TotalSpace F E} {f' : verticalBundle M' → TotalSpace F E}

/-- The point of the simplex over which a triple of a trace lies. -/
def graphPathPoint (hP : IsPath P) (z : GraphInf F E 1 m) : ExtSimplex l :=
  pathPoint hP (graphTime z) (graphParam z)

/-- The ambient space with more coordinates, by padding with zeros. -/
def padAmbient (r R l : ℕ) : Ambient r 1 l →L[ℝ] Ambient R 1 l :=
  (padCLM r R).prodMap (ContinuousLinearMap.id ℝ _)

/-- The inner product of padded vectors. -/
theorem sum_padCLM_mul (h : r ≤ R) (a b : Fin r → ℝ) :
    ∑ i, padCLM r R a i * padCLM r R b i = ∑ i, a i * b i := by
  rw [← dotInf_extendZero, extendZero_padCLM h, extendZero_padCLM h, dotInf_extendZero]

/-- Where two realisations have the same graph the larger is the smaller padded by zeros. -/
theorem mem_pad_iff (h : r ≤ R)
    (hff : ∀ z : GraphInf F E 1 l, z.1.1.2.2 ∈ O → (z ∈ bundleGraph f ↔ z ∈ bundleGraph f'))
    {y' : Total R 1 l} (hy : y'.2.2 ∈ O) :
    y' ∈ M' ↔ ∃ y ∈ M, (padCLM r R y.1, y.2) = y' := by
  constructor
  · intro h'
    obtain ⟨q, hq⟩ := (hff _ hy).2 ⟨⟨(y', 0), h', Submodule.zero_mem _⟩, rfl⟩
    refine ⟨q.1.1, q.2.1, Prod.ext (extendZero_injective R ?_)
      (congrArg (fun w : GraphInf F E 1 l => w.1.1.2) hq)⟩
    rw [extendZero_padCLM h]
    exact congrArg (fun w : GraphInf F E 1 l => w.1.1.1) hq
  · rintro ⟨y, hyM, rfl⟩
    obtain ⟨q, hq⟩ := (hff _ hy).1 ⟨⟨(y, 0), hyM, Submodule.zero_mem _⟩, rfl⟩
    have he : q.1.1 = (padCLM r R y.1, y.2) := Prod.ext (extendZero_injective R
      ((congrArg (fun w : GraphInf F E 1 l => w.1.1.1) hq).trans (extendZero_padCLM h _).symm))
      (congrArg (fun w : GraphInf F E 1 l => w.1.1.2) hq)
    exact he ▸ q.2.1

/-- There the tangent spaces are the padded ones. -/
theorem tangentSpace_pad (h : r ≤ R) (hM : IsSubmersed d M) (hO : IsOpen O)
    (hff : ∀ z : GraphInf F E 1 l, z.1.1.2.2 ∈ O → (z ∈ bundleGraph f ↔ z ∈ bundleGraph f'))
    {y : Total r 1 l} (hy : y ∈ M) (hyO : y.2.2 ∈ O) :
    tangentSpace (Total.toAmbient '' M') (Total.toAmbient (padCLM r R y.1, y.2)) =
      (tangentSpace (Total.toAmbient '' M) y.toAmbient).map
        (padAmbient r R l : Ambient r 1 l →ₗ[ℝ] Ambient R 1 l) := by
  obtain ⟨-, c, G, -, hG, -⟩ := hM y hy
  have hinj : Function.Injective (padAmbient r R l) := fun u v he =>
    Prod.ext (extendZero_injective r (by
      rw [← extendZero_padCLM h, ← extendZero_padCLM h]
      exact congrArg (extendZero R) (congrArg Prod.fst he :)))
      (congrArg Prod.snd he :)
  have hleft : ∀ e, padAmbient R r l (padAmbient r R l e) = e := fun e => by
    refine Prod.ext (funext fun i => ?_) rfl
    simp [padAmbient, padCLM, lt_of_lt_of_le i.2 h]
  obtain ⟨W, hW, hWO⟩ :=
    exists_isOpen_ambient_of_isOpen (k := 1) R (hO.preimage continuous_snd)
  have hyW : padAmbient r R l y.toAmbient ∈ W := (hWO (padCLM r R y.1, y.2)).2 hyO
  have hfd : fderiv ℝ (padAmbient r R l) y.toAmbient = padAmbient r R l :=
    (padAmbient r R l).fderiv
  have key := tangentSpace_image (M' := Total.toAmbient '' M') (Φ := padAmbient r R l)
    hG ⟨y, hy, rfl⟩ (padAmbient r R l).contDiff (hfd.symm ▸ hinj) ?_ ?_
  · rw [hfd] at key
    exact key
  · filter_upwards [(padAmbient r R l).continuous.continuousAt.preimage_mem_nhds
      (hW.mem_nhds hyW)] with e he
    rintro ⟨x, hx, rfl⟩
    exact ⟨_, (mem_pad_iff h hff ((hWO (padCLM r R x.1, x.2)).1 he)).2 ⟨x, hx, rfl⟩, rfl⟩
  · intro V hV
    filter_upwards [hW.mem_nhds hyW, (padAmbient R r l).continuous.continuousAt.preimage_mem_nhds
      (by rwa [hleft] : V ∈ 𝓝 (padAmbient R r l (padAmbient r R l y.toAmbient)))] with e he heV
    rintro ⟨y', hy', rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_pad_iff h hff ((hWO y').1 he)).1 hy'
    refine ⟨x.toAmbient, ⟨⟨x, hx, rfl⟩, ?_⟩, rfl⟩
    have : padAmbient R r l (padAmbient r R l x.toAmbient) ∈ V := heV
    rwa [hleft] at this

/-- A triple of the trace of the smaller realisation is one of the trace of the larger. -/
theorem traceMap_pad (h : r ≤ R) (hP : IsPath P) (hO : IsOpen O) (hup : IsUpright d M)
    (hup' : IsUpright d M')
    (hff : ∀ z : GraphInf F E 1 l, z.1.1.2.2 ∈ O → (z ∈ bundleGraph f ↔ z ∈ bundleGraph f'))
    {x : Total r 1 m} {v : (Fin r → ℝ) × (Fin 1 → ℝ)} (hx : x ∈ traceTotal hP ⁻¹' M)
    (hv : v ∈ verticalSpace (traceTotal hP ⁻¹' M) x)
    (hxO : pathPoint hP (x.2.1 0) x.2.2 ∈ O) :
    ((x.toInf, (extendZero r v.1, v.2)), traceMap hP f ⟨(x, v), hx, hv⟩) ∈
      bundleGraph (traceMap hP f') := by
  set y := traceTotal hP x
  set x' : Total R 1 m := (padCLM r R x.1, x.2)
  have hy : traceTotal hP x' ∈ M' :=
    (mem_pad_iff h hff (y' := traceTotal hP x') hxO).2 ⟨y, hx, rfl⟩
  have hT := tangentSpace_pad h hup.1 hO hff (y := y) hx hxO
  have hy' : (padCLM r R y.1, y.2) = traceTotal hP x' := rfl
  rw [hy'] at hT
  have hv' : (padCLM r R v.1, v.2) ∈ verticalSpace (traceTotal hP ⁻¹' M') x' := by
    rw [mem_verticalSpace_trace hP hup' hy, hT]
    exact ⟨_, (mem_verticalSpace_trace hP hup hx).1 hv, rfl⟩
  set w := verticalProjection M y v
  have hw : w ∈ verticalSpace M y := verticalProjection_mem _ _
  have hw' : (padCLM r R w.1, w.2) ∈ verticalSpace M' (traceTotal hP x') := by
    rw [mem_verticalSpace_iff, hT]
    exact ⟨_, mem_verticalSpace_iff.1 hw, rfl⟩
  have hproj : verticalProjection M' (traceTotal hP x') (padCLM r R v.1, v.2) =
      (padCLM r R w.1, w.2) := by
    refine verticalProjection_eq_of_orthogonal hw' fun u hu => ?_
    rw [mem_verticalSpace_iff, hT] at hu
    obtain ⟨k, hk, hke⟩ := hu
    have hku : padCLM r R k.1 = u.1 := congrArg Prod.fst hke
    have hk2 : k.2.1 = u.2 := congrArg (fun e : Ambient R 1 l => e.2.1) hke
    have hk3 : k.2.2 = 0 := congrArg (fun e : Ambient R 1 l => e.2.2) hke
    have hkv : (k.1, k.2.1) ∈ verticalSpace M y := by
      rw [mem_verticalSpace_iff]
      have he : ((k.1, k.2.1, 0) : Ambient r 1 l) = k := Prod.ext rfl (Prod.ext rfl hk3.symm)
      rw [he]
      exact hk
    have h0 := sum_mul_eq_zero_of_verticalProjection_eq_zero (v := v - w)
      (by rw [map_sub, verticalProjection_eq_self hw, sub_self]) hkv
    rw [← sum_padCLM_mul h] at h0
    simpa [← hku, ← hk2, sub_mul] using h0
  refine ⟨⟨(x', (padCLM r R v.1, v.2)), hy, hv'⟩, Prod.ext (Prod.ext (Prod.ext
    (extendZero_padCLM h _) rfl) (Prod.ext (extendZero_padCLM h _) rfl)) ?_⟩
  change f' _ = f ⟨(y, w), hx, hw⟩
  refine bundleGraph_apply ?_
  refine (hff _ hxO).1 ⟨⟨(y, w), hx, hw⟩, ?_⟩
  simp only [hproj, Total.toInf, extendZero_padCLM h]
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
  exact (extendZero_padCLM h y.1).symm

/-- The traces of two realisations have the same graph over the points that the path carries to
parameters over which the realisations have the same graph. -/
theorem bundleGraph_traceMap_congr (hP : IsPath P) (hO : IsOpen O) (hup : IsUpright d M)
    (hup' : IsUpright d M')
    (hff : ∀ z : GraphInf F E 1 l, z.1.1.2.2 ∈ O → (z ∈ bundleGraph f ↔ z ∈ bundleGraph f'))
    {z : GraphInf F E 1 m} (hz : graphPathPoint hP z ∈ O) :
    z ∈ bundleGraph (traceMap hP f) ↔ z ∈ bundleGraph (traceMap hP f') := by
  wlog h : r ≤ R generalizing r R
  · exact (this hup' hup (fun w hw => (hff w hw).symm) (le_of_not_ge h)).symm
  constructor
  · rintro ⟨⟨⟨x, v⟩, hx, hv⟩, rfl⟩
    exact traceMap_pad h hP hO hup hup' hff hx hv hz
  · rintro ⟨⟨⟨x', v'⟩, hx', hv'⟩, rfl⟩
    obtain ⟨y, hy, hye⟩ := (mem_pad_iff h hff (y' := traceTotal hP x') hz).1 hx'
    let x : Total r 1 m := (y.1, x'.2)
    have hyx : traceTotal hP x = y := Prod.ext rfl (congrArg Prod.snd hye).symm
    have hx : x ∈ traceTotal hP ⁻¹' M := show traceTotal hP x ∈ M from hyx ▸ hy
    have hT := tangentSpace_pad h hup.1 hO hff (y := traceTotal hP x) hx hz
    have hye' : padCLM r R x.1 = x'.1 := congrArg Prod.fst hye
    have hk := (mem_verticalSpace_trace hP hup' hx').1 hv'
    rw [show traceTotal hP x' = (padCLM r R (traceTotal hP x).1, (traceTotal hP x).2) from
      Prod.ext hye'.symm rfl, hT] at hk
    obtain ⟨k, hk, hke⟩ := hk
    have hk1 : padCLM r R k.1 = v'.1 := congrArg Prod.fst hke
    have hv : (k.1, v'.2) ∈ verticalSpace (traceTotal hP ⁻¹' M) x := by
      rw [mem_verticalSpace_trace hP hup hx]
      have he : k = ((k.1, v'.2, v'.2 0 • speed P (x.2.1 0) x.2.2.1) : Ambient r 1 l) :=
        Prod.ext rfl (congrArg Prod.snd hke :)
      exact he ▸ hk
    have hz' := traceMap_pad h hP hO hup hup' hff hx hv hz
    have h1 : extendZero r x.1 = extendZero R x'.1 := by rw [← hye', extendZero_padCLM h]
    have h2 : extendZero r k.1 = extendZero R v'.1 := by rw [← hk1, extendZero_padCLM h]
    refine ⟨⟨(x, (k.1, v'.2)), hx, hv⟩, Prod.ext (Prod.ext (Prod.ext h1 rfl)
      (Prod.ext h2 rfl)) (bundleGraph_apply (f := traceMap hP f') (q := ⟨(x', v'), hx', hv'⟩) ?_).symm⟩
    simp only [Total.toInf, h1, h2] at hz' ⊢
    exact hz'

end StableMappingClass.Trace
